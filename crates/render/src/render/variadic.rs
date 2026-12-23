//! The `va_list` a function's `va_start` sets up, and each `va_arg` on it,
//! as the C it prints names them.

use rustc_hash::FxHashSet;

use vlk_ir::ir::va_list::Arg;
use vlk_ir::ir::{Call, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};

use super::expr::Ctx;
use super::lines::Body;
use super::{Node, Symbols};

pub(super) struct Plan {
    pub name: String,
    pub last: String,
    pub result: String,
}

impl Plan {
    pub fn start(&self, ctx: &Ctx<'_>) -> String {
        let last = ctx
            .interface
            .params
            .last()
            .map_or(&self.last, |param| &param.name);
        format!("va_start({}, {last});", self.name)
    }
}

/// A `va_start` past the first, which the function's declarations have.
pub(super) fn restart(start: vlk_ir::ir::va_list::Start, ctx: &Ctx<'_>) -> String {
    match ctx.variadic {
        Some(plan) if start.again => format!("va_end({});\n{}", plan.name, plan.start(ctx)),
        _ => String::new(),
    }
}

/// What recovery takes from the program, when the C the function prints can
/// use the names of the argument list macros.
pub(super) fn facts<'a>(
    ir: &FunctionIr,
    symbols: &Symbols,
    takes_list: &'a dyn Fn(&Stmt) -> Option<usize>,
) -> Option<vlk_analysis::passes::va_list::Facts<'a>> {
    let clashes = ir.params.iter().any(|param| param.name == "va_list")
        || ir.stack_params.iter().any(|param| param.name == "va_list")
        || ["va_list", "va_start", "va_arg", "va_end", "va_copy"]
            .iter()
            .any(|name| {
                symbols.reserved_names.contains(*name)
                    || ir
                        .name
                        .as_ref()
                        .is_some_and(|function| vlk_types::types::sanitize(function) == *name)
            });
    (!clashes).then(|| vlk_analysis::passes::va_list::Facts {
        format: symbols.target_format,
        declared_variadic: symbols.variadic_functions.get(&ir.addr)
            == Some(&(ir.params.len() + ir.stack_params.len())),
        takes_list,
    })
}

/// The position of the `va_list` that the library function a call reaches
/// takes.
pub(super) fn takes_list(call: &Stmt, symbols: &super::FunctionSymbols<'_>) -> Option<usize> {
    let StmtKind::Call(Call {
        target, through, ..
    }) = &call.kind
    else {
        return None;
    };
    let name = match (through, target) {
        (Some(Expr::Load { addr, .. }), _) if let Expr::Const(slot) = addr.as_ref() => {
            symbols.import_name(slot)?.clone()
        }
        (None, Some(target)) if symbols.import_thunks.contains(target) => {
            symbols.function_name(*target)
        }
        _ => return None,
    };
    symbols
        .library_prototypes
        .get(&vlk_types::types::sanitize(&name))
        .or_else(|| {
            vlk_prototypes::prototypes::of(
                &name,
                symbols.target_format == Some(vlk_base::target::Format::MachO),
            )
        })?
        .list()
}

/// Whether the ABI of `ir` makes `va_list` a structure rather than an array
/// or a pointer.
pub(super) fn is_structure(ir: &FunctionIr) -> bool {
    use vlk_types::types::Convention;
    matches!(ir.convention, Convention::Aapcs32 | Convention::Aapcs64)
}

pub(super) fn list_name(ctx: &Ctx<'_>) -> String {
    ctx.variadic
        .map_or_else(|| "varargs".to_owned(), |plan| plan.name.clone())
}

/// The address a call that takes the list gets, which a list that is a
/// pointer holds.
pub(super) fn address(ctx: &Ctx<'_>) -> String {
    let bits = u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8;
    let name = list_name(ctx);
    if is_structure(ctx.ir) {
        format!("*(uint{bits}_t *)&{name}")
    } else {
        format!("(uint{bits}_t){name}")
    }
}

/// The names of the list `ir` sets up, when it has `va_start`.
pub(super) fn plan(ir: &FunctionIr, symbols: &Symbols) -> Option<Plan> {
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts().any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Machine {
                instruction: MachineInstruction::VaStart(_),
                ..
            }
        )
    }) {
        return None;
    }
    let mut used = FxHashSet::default();
    for stmt in stmts() {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        used.extend(writes);
        used.extend(reads);
    }
    let mut reserved = super::names::Names::over(
        [
            &symbols.reserved_names,
            &symbols.written().functions,
            &symbols.written().data,
            &symbols.written().import_slots,
        ],
        [],
    );
    reserved.extend(ir.debug_registers.iter().map(|(_, name)| name.clone()));
    reserved.extend(ir.params.iter().map(|param| param.name.clone()));
    reserved.extend(ir.stack_params.iter().map(|param| param.name.clone()));
    reserved.extend(ir.debug_locals.iter().map(|local| local.name.clone()));
    for index in used {
        reserved.insert(vlk_ir::ir::reg_name(ir.isa, index, 64));
    }
    Some(Plan {
        name: super::vacant_name("varargs", &mut reserved),
        result: super::vacant_name("variadic_result", &mut reserved),
        last: match ir.stack_params.last() {
            Some(param) => param.name.clone(),
            None => ir.params.last()?.name.clone(),
        },
    })
}

/// `va_arg` on the function's list for the argument `arg` reads: a double,
/// or a signed integer of its width, as the default argument promotions
/// leave an integer argument.
fn value(arg: Arg, ctx: &Ctx<'_>) -> String {
    let ty = match (arg.float, arg.width, arg.signed) {
        (true, ..) => "double",
        (false, 8, _) => "long long",
        (false, _, true) => "int",
        (false, _, false) => "unsigned int",
    };
    let name = ctx.variadic.map_or("varargs", |plan| plan.name.as_str());
    format!("va_arg({name}, {ty})")
}

pub(super) fn statement(arg: Arg, dest: RegRef, ctx: &Ctx<'_>) -> String {
    let value = value(arg, ctx);
    let value = if arg.float && !ctx.floats.contains_key(&dest.index) {
        super::expr::float_bits(value, vlk_types::types::Precision::Double).text
    } else {
        value
    };
    format!("{} = {value};", ctx.register(dest.index, dest.width))
}

/// Whether `value` comes out the same after `va_end` as before it: it reads
/// constants and variables alone, none of them printed as the `va_arg` it
/// holds. The list is no variable of the frame any more.
pub(super) fn unchanged_by_end(value: &Expr, ctx: &Ctx<'_>) -> bool {
    match value {
        Expr::Reg { index, .. } => !ctx
            .fused
            .borrow()
            .as_ref()
            .is_some_and(|(read, _)| read == index),
        Expr::Load { addr, .. } => super::aggregates::frame_offset(addr, ctx).is_some(),
        value => vlk_ir::ir::visit::children(value)
            .into_iter()
            .all(|part| unchanged_by_end(part, ctx)),
    }
}

/// `va_arg` printed where the statement after it, its one reader, reads it.
pub(super) fn in_reader(stmt: &Stmt, next: &Node, depth: usize, ctx: &Ctx<'_>) -> Option<Body> {
    let StmtKind::Machine {
        instruction: MachineInstruction::VaArg(arg),
        outputs,
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let [dest] = outputs.as_slice() else {
        return None;
    };
    // C leaves open whether a call's `va_arg` argument comes before the list
    // itself is handed over.
    if arg.float
        || !ctx.read_once.contains(&dest.index)
        || !matches!(next, Node::Stmt(next)
            if vlk_ir::ir::visit::statement_reads_register(next, dest.index)
                && !next.operands().into_iter().any(vlk_ir::ir::va_list::is_list))
    {
        return None;
    }
    let value = value(*arg, ctx);
    let captured = super::int::Printed::word(value.clone());
    let rendered = super::calls::read_in(captured, dest.index, ctx, || {
        let mut rendered = Body::default();
        super::render_node(next, depth, &mut rendered, ctx);
        rendered
    });
    let lines = rendered.lines.iter().map(|line| line.text.as_str());
    super::calls::reads_once(lines, &value, &ctx.register(dest.index, 64)).then_some(rendered)
}
