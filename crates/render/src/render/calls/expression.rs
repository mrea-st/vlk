use super::arguments::{Argument, ParameterTypes, Parameters, arguments, declared_argument};
use super::{
    Call, Ctx, Expr, Stmt, StmtKind, called_slot, identity_output, pointer_function, pointer_type,
    results, return_type,
};
use vlk_ir::ir::Passed;
use vlk_types::types::CType;

/// The expression that names the function a call reaches.
fn callee_expression(call: &Stmt, ctx: &Ctx<'_>) -> String {
    if let Some(callee) = ctx.virtual_tables.callee(call, ctx) {
        return callee;
    }
    let StmtKind::Call(Call {
        target,
        through,
        convention,
        ..
    }) = &call.kind
    else {
        unreachable!("a call expression requires a call");
    };
    let word_type = if vlk_arch::arch::pointer_bytes(ctx.isa) == 4 {
        "uint32_t"
    } else {
        "uint64_t"
    };
    let returned = || match results(call, ctx) {
        Some(results) => super::super::results::type_name(results),
        None if super::extended_outputs(call, ctx).is_some() => "long double".to_owned(),
        None => word_type.to_owned(),
    };
    match (through, target) {
        _ if convention.is_system_call() => "syscall".to_owned(),
        (Some(through), _)
            if let Some(slot) = called_slot(through, ctx.isa)
                && let Some(name) = ctx.symbols.import_name(&slot) =>
        {
            vlk_types::types::sanitize(name)
        }
        (Some(through), _) if let Some(function) = pointer_type(call, ctx) => {
            // A word that holds the pointer is no function.
            let printed = crate::render::expr::print_value_at(through, ctx, 64, false);
            let text = if printed.is_pointer() {
                super::super::render_value(through, ctx)
            } else {
                let pointer = CType::pointer_to(function.clone());
                super::super::conformed(through, printed, Some(&pointer), ctx).text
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
            let returned = returned();
            if text.contains(char::is_whitespace) {
                format!("(({returned} (*)())({text}))")
            } else {
                format!("(({returned} (*)()){text})")
            }
        }
        (None, Some(target)) => ctx.symbols.function_name(*target),
        (None, None) => format!(
            "(({} (*)())(uintptr_t){}())",
            returned(),
            ctx.call_outputs.dynamic_target
        ),
    }
}

/// Whether the call prints as a cast to a function returning a machine word, which
/// is its result's type when no other is known.
pub(super) fn returns_word(call: &Stmt, ctx: &Ctx<'_>) -> bool {
    let StmtKind::Call(Call {
        target,
        through,
        convention,
        ..
    }) = &call.kind
    else {
        return false;
    };
    if convention.is_system_call() || ctx.virtual_tables.callee(call, ctx).is_some() {
        return false;
    }
    match (through, target) {
        (Some(through), _)
            if called_slot(through, ctx.isa)
                .is_some_and(|slot| ctx.symbols.import_name(&slot).is_some()) =>
        {
            false
        }
        (Some(_), _) | (None, None) => true,
        (None, Some(_)) => false,
    }
}

/// The selector a message send passes as `argument`, read from its slot
/// directly or through the register that holds it.
fn selector<'a>(argument: Option<&Expr>, ctx: &'a Ctx<'_>) -> Option<&'a String> {
    let slot = match argument {
        Some(Expr::Load { addr, width: 8, .. }) => match addr.as_ref() {
            Expr::Const(slot, _) => Some(*slot),
            _ => None,
        },
        Some(Expr::Reg { index, width: 64 }) => ctx.call_outputs.selector_slots.get(index).copied(),
        _ => None,
    };
    slot.and_then(|slot| ctx.symbols.objc_selectors.get(&slot))
}

const UNKNOWN_ARGUMENTS: &str = "/* unknown call arguments */";

pub(in crate::render) fn expression(call: &Stmt, ctx: &Ctx<'_>) -> String {
    let text = typed_expression(call, ctx);
    let text = if let StmtKind::Call(Call {
        undecided: true, ..
    }) = &call.kind
        && !text.contains(UNKNOWN_ARGUMENTS)
    {
        format!("{UNKNOWN_ARGUMENTS} {text}")
    } else {
        text
    };
    // A float returned as raw bits, in an integer or a float register, comes back as them.
    match &call.kind {
        StmtKind::Call(Call {
            target: Some(target),
            through: None,
            ..
        }) => match ctx
            .ir
            .callee(*target)
            .and_then(|callee| callee.float_bits.as_ref()?.result)
        {
            Some(precision) => super::super::expr::float_bits(text, precision).text,
            None => text,
        },
        _ => text,
    }
}

fn typed_expression(call: &Stmt, ctx: &Ctx<'_>) -> String {
    if let Some(expression) = super::super::com_calls::expression(call, ctx) {
        return expression;
    }
    let StmtKind::Call(Call {
        target,
        through,
        args,
        convention,
        ..
    }) = &call.kind
    else {
        unreachable!("a call expression requires a call");
    };
    if let Some(signature) = super::composites::signature(call, ctx) {
        let callee = callee_expression(call, ctx);
        let known = ParameterTypes {
            recovered: super::composites::recovered(signature, ctx.ir),
            unread: false,
        };
        let scalar = |position: usize, value: &Expr, ty: &CType| match ty.precision() {
            Some(precision) => super::super::expr::float(value, precision, ctx).text,
            None => {
                let printed = declared_argument(value, ty, known, ctx);
                let text = super::super::naming::whole(printed.text.clone());
                if known.recovered && through.is_none() {
                    super::open::argument(&callee, position, &printed, text, &ctx.opened)
                } else {
                    text
                }
            }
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
            let name = if known.recovered && through.is_none() {
                super::open::callee(&callee, arguments.len(), returns_used, &ctx.opened)
            } else {
                callee
            };
            return format!("{name}({})", whole(arguments));
        }
    }
    let unknown_arguments = args.is_none() && ctx.isa == vlk_base::target::Isa::I386;
    let callee = callee_expression(call, ctx);
    let returns_used = call
        .call_outputs()
        .iter()
        .any(|output| ctx.call_outputs.used(call, output) && !identity_output(call, output, ctx));
    let pointed = pointer_function(call, ctx);
    if !callee.contains(['(', ')', ' ', '*'])
        && !callee.starts_with("__builtin_")
        && pointed.is_none()
    {
        ctx.taken.borrow_mut().insert(callee.clone());
        ctx.call_returns_used
            .borrow_mut()
            .entry(callee.clone())
            .and_modify(|seen| *seen |= returns_used)
            .or_insert(returns_used);
    }
    let direct = target.filter(|_| through.is_none());
    let own = direct == Some(ctx.ir.addr);
    let called = target.and_then(|target| ctx.ir.callee(target));
    let signature = called.and_then(|callee| callee.signature.as_ref());
    let unused = called.and_then(|callee| callee.unread.as_ref());
    let promoted = unused.filter(|types| {
        types
            .params
            .iter()
            .any(vlk_types::types::promoted_parameter)
    });
    let recovered_types = promoted
        .map(|types| &types.params)
        .or_else(|| called?.arguments.as_ref());
    let virtual_signature = ctx.virtual_tables.signature(call, ctx);
    let parameters: Option<Vec<&CType>> = if let Some(signature) = virtual_signature {
        Some(signature.params.iter().map(|(_, ty)| ty).collect())
    } else if let Some((params, _)) = pointed {
        Some(params.iter().collect())
    } else if own {
        Some(match ctx.abi {
            Some(plan) => plan.params.iter().map(|(_, ty)| ty).collect(),
            None => ctx.interface.parameters().map(|(_, ty)| ty).collect(),
        })
    } else {
        signature
            .map(|signature| signature.params.iter().map(|(_, ty)| ty).collect())
            .or_else(|| recovered_types.map(|types| types.iter().collect()))
    };
    let recovered =
        virtual_signature.is_none() && !own && signature.is_none() && recovered_types.is_some();
    // What the callee does not read, the call need not set.
    let open = unused.filter(|_| !unknown_arguments && direct.is_some() && signature.is_none());
    let expected = open.map_or(0, |types| types.params.len());
    let count = args.as_ref().map_or(0, Vec::len).max(expected);
    let semantic_name = direct
        .and_then(|target| ctx.symbols.original_functions.get(&target))
        .map(|name| vlk_types::types::sanitize(name));
    let standard = vlk_prototypes::prototypes::of(
        semantic_name.as_deref().unwrap_or(&callee),
        ctx.symbols.target_format == Some(vlk_base::target::Format::MachO),
    );
    let address = super::named_address(call, ctx.isa);
    let undeclared = super::undeclared_result(ctx.ir, address.as_slice());
    let variadic = called
        .filter(|_| direct.is_some())
        .and_then(|callee| callee.named_parameters.as_ref())
        .map(|params| vlk_prototypes::prototypes::Prototype {
            params: params.clone(),
            parameter_names: Vec::new(),
            ret: undeclared.clone(),
            variadic: true,
            format: None,
            scans: false,
        });
    let library = ctx.symbols.library_prototypes.get(&callee);
    let of_program = library.is_none() && variadic.is_some();
    let library = library.or(variadic.as_ref());
    let unread = open.is_some() && promoted.is_none();
    // A callee whose declaration is known takes each argument as the type
    // it declares: an integer converts to its parameter's width as C
    // converts it, and a pointer is passed as one.
    let known = if unread {
        Parameters::Untyped
    } else if (through.is_none() || virtual_signature.is_some() || pointed.is_some())
        && let Some(types) = &parameters
        && types.len() == count
    {
        Parameters::Types(
            types.clone(),
            ParameterTypes {
                recovered,
                unread: recovered && promoted.is_some(),
            },
        )
    } else if let Some(prototype) = library.or(standard) {
        Parameters::Library {
            prototype,
            standard: if library.is_some() {
                standard
            } else {
                Some(prototype)
            },
            recovered: of_program,
        }
    } else {
        Parameters::Unknown
    };
    let mut passed = arguments(call, &known, parameters.as_deref(), ctx);
    let first = args.as_ref().and_then(|values| values.first());
    if let (Some(Expr::Const(number, _)), Some(argument)) = (first, passed.first_mut())
        && let Some(call) =
            vlk_prototypes::prototypes::syscalls::called(ctx.isa, *convention, *number)
    {
        argument.noted(format!("SYS_{}", call.name));
    }
    if callee == "objc_msgSend"
        && let Some(selector) = selector(args.as_ref().and_then(|args| args.get(1)), ctx)
        && let Some(argument) = passed.get_mut(1)
    {
        argument.noted(format!("@selector({selector})"));
    }
    passed.resize_with(count, Argument::missing);
    if unread {
        return open_call(&callee, &passed, returns_used, ctx);
    }
    // A list left as the frame object it is has a type of its own; where
    // `va_list` is a structure, no cast makes it one.
    let list = super::super::variadic::takes_list(call, ctx.symbols).filter(|position| {
        args.as_ref()
            .and_then(|values| values.get(*position))
            .is_none_or(|value| !vlk_ir::ir::va_list::is_list(value))
    });
    let unlike_list = list.is_some() && super::super::variadic::is_structure(ctx.ir);
    if !unlike_list && let Some(argument) = list.and_then(|position| passed.get_mut(position)) {
        argument.untyped();
    }
    let returned = return_type(call, ctx);
    let prototype = library.or_else(|| {
        standard.filter(|prototype| match returned {
            Some(ty) => *ty == prototype.ret,
            None => !returns_used,
        })
    });
    let unmatched = if unknown_arguments {
        Some(returned.unwrap_or(&undeclared))
    } else if own
        && parameters
            .as_ref()
            .is_some_and(|params| params.len() != count)
    {
        Some(&ctx.interface.ret_type)
    } else if unlike_list
        || prototype.is_none()
            && super::super::support::header_declares_import(&callee, ctx.symbols)
    {
        Some(returned.unwrap_or(&undeclared))
    } else {
        prototype
            .filter(|prototype| {
                count < prototype.params.len()
                    || (!prototype.variadic && count != prototype.params.len())
            })
            .map(|prototype| &prototype.ret)
    };
    let callee = if let Some(ret) = unmatched {
        let ret = results(call, ctx).map_or_else(
            || ret.clone(),
            |results| CType::Named(super::super::results::type_name(results)),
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
    if parameters.is_none() && direct.is_some() {
        let set = passed
            .iter()
            .rposition(|argument| !argument.is_unset())
            .map_or(0, |last| last + 1);
        passed.truncate(set);
    }
    if recovered
        && let Some(order) = called.and_then(|callee| callee.order.as_ref())
        && let Some(values) = args
        && values.len() == passed.len()
        && Passed::cover(order, passed.len())
    {
        let ordered = order
            .iter()
            .enumerate()
            .map(|(position, place)| match place {
                Passed::Argument(at) => passed[*at].open_text(&callee, position, ctx),
                Passed::Structure(ty, words) => {
                    super::composites::gathered(ty, &values[words.clone()], ctx)
                }
            })
            .collect();
        let name = super::open::callee(&callee, order.len(), returns_used, &ctx.opened);
        return format!("{name}({})", whole(ordered));
    }
    if direct.is_some() && unmatched.is_none() {
        open_call(&callee, &passed, returns_used, ctx)
    } else {
        format!("{callee}({})", written(&passed, ctx))
    }
}

/// A call to a function whose definition may say what it takes and returns, which the call
/// may `read`.
fn open_call(callee: &str, arguments: &[Argument<'_>], read: bool, ctx: &Ctx<'_>) -> String {
    let name = super::open::callee(callee, arguments.len(), read, &ctx.opened);
    let arguments: Vec<String> = arguments
        .iter()
        .enumerate()
        .map(|(position, argument)| argument.open_text(callee, position, ctx))
        .collect();
    format!("{name}({})", arguments.join(", "))
}

fn written(arguments: &[Argument<'_>], ctx: &Ctx<'_>) -> String {
    whole(
        arguments
            .iter()
            .map(|argument| argument.text(ctx))
            .collect(),
    )
}

fn whole(arguments: Vec<String>) -> String {
    arguments
        .into_iter()
        .map(super::super::naming::whole)
        .collect::<Vec<_>>()
        .join(", ")
}
