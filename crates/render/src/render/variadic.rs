//! The lists a function's `va_start` and `va_copy` set up, and each `va_arg`
//! on one, as the C it prints names them.

use vlk_arch::arch::pointer_bytes;
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::va_list::{Arg, open_at_returns, started};
use vlk_ir::ir::{Call, Expr, FunctionIr, MachineInstruction, Operation, RegRef, Stmt, StmtKind};
use vlk_types::types::CType;

use super::expr::Ctx;
use super::int::Printed;
use super::lines::Body;
use super::names::Names;
use super::{Node, Symbols};

pub(super) struct Plan {
    /// Each list by how far it is from the stack pointer on entry, the one the function
    /// starts with first.
    lists: Vec<(i64, String)>,
    /// The lists that end where the function returns.
    left: Vec<i64>,
    last: String,
    pub result: String,
    /// What the names of the list and its macros begin with where the function declares a
    /// convention whose list is not the platform's.
    prefix: &'static str,
}

impl Plan {
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.lists.iter().map(|(_, name)| name.as_str())
    }

    pub fn declarations(&self) -> impl Iterator<Item = String> {
        let list = move |name| format!("{}va_list {name};", self.prefix);
        self.names().map(list)
    }

    /// The name of the list at the address `list`, or that a list that is a pointer is
    /// loaded from.
    fn name(&self, list: &Expr) -> &str {
        let at = place(list);
        let found = self.lists.iter().find(|(place, _)| *place == at);
        found.map_or("varargs", |(_, name)| name)
    }

    fn start(&self, name: &str, ctx: &Ctx<'_>) -> String {
        let last = match ctx.abi {
            Some(plan) => plan.params.last().map(|(name, _)| name.as_str()),
            None => ctx.interface.parameters().last().map(|(name, _)| name),
        };
        let last = last.unwrap_or(&self.last);
        format!("{}va_start({name}, {last});", self.prefix)
    }

    /// The `va_start` the function begins with.
    pub fn first(&self, ctx: &Ctx<'_>) -> Option<String> {
        Some(self.start(self.names().next()?, ctx))
    }

    /// Ends the lists still open where the function returns, the last one first, each
    /// with `after` past it.
    pub fn end(&self, after: &str) -> String {
        self.lists
            .iter()
            .rev()
            .filter(|(at, _)| self.left.contains(at))
            .map(|(_, name)| format!("{}{after}", self.close(name)))
            .collect()
    }

    fn close(&self, name: &str) -> String {
        format!("{}va_end({name});", self.prefix)
    }
}

fn place(list: &Expr) -> i64 {
    match list {
        Expr::Load { addr, .. } => split_offset(addr).1,
        list => split_offset(list).1,
    }
}

/// `va_start` past the first, which the function's declarations have, `va_copy` or
/// `va_end`.
pub(super) fn statement(
    instruction: MachineInstruction,
    inputs: &[Expr],
    ctx: &Ctx<'_>,
) -> Option<String> {
    let plan = ctx.variadic?;
    let name = plan.name(inputs.first()?);
    match instruction {
        MachineInstruction::VaStart(start) if start.again => Some(plan.start(name, ctx)),
        MachineInstruction::VaCopy(_) => {
            let from = plan.name(inputs.get(1)?);
            Some(format!("{}va_copy({name}, {from});", plan.prefix))
        }
        MachineInstruction::VaEnd(_) => Some(plan.close(name)),
        _ => None,
    }
}

/// What recovery takes from the program, when the C the function prints can
/// use the names of the argument list macros.
pub(super) fn facts<'a>(
    ir: &FunctionIr,
    symbols: &Symbols,
    takes_list: &'a dyn Fn(&Stmt) -> Option<usize>,
) -> Option<vlk_analysis::passes::va_list::Facts<'a>> {
    let clashes = ir
        .declaration
        .params
        .iter()
        .any(|param| param.name == "va_list")
        || ir
            .declaration
            .stack_params
            .iter()
            .any(|param| param.name == "va_list")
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
            == Some(&(ir.declaration.params.len() + ir.declaration.stack_params.len())),
        // The functions of the library take the list of the platform.
        takes_list: if prefix(ir).is_empty() {
            takes_list
        } else {
            &|_| None
        },
    })
}

fn prefix(ir: &FunctionIr) -> &'static str {
    let declared = ir.callee(ir.addr).and_then(|own| own.convention);
    if declared == Some(vlk_types::types::Convention::Win64) {
        "__builtin_ms_"
    } else {
        ""
    }
}

/// The position of the `va_list` that the library function a call reaches
/// takes.
pub(super) fn takes_list(
    call: &Stmt,
    isa: vlk_base::target::Isa,
    symbols: &super::FunctionSymbols<'_>,
) -> Option<usize> {
    let Call {
        target, through, ..
    } = call.call()?;
    let name = match (through, target) {
        (Some(through), _) => {
            let slot = vlk_prototypes::prototypes::pointer_slot(isa, through)?;
            symbols.import_name(&slot)?.clone()
        }
        (None, Some(target)) if symbols.import_thunks.contains(target) => {
            symbols.function_name(*target)
        }
        _ => return None,
    };
    symbols.library_prototype(&name)?.list()
}

/// Whether the ABI of `ir` makes `va_list` a structure rather than an array
/// or a pointer.
pub(super) fn is_structure(ir: &FunctionIr) -> bool {
    use vlk_types::types::Convention;
    matches!(
        ir.declaration.convention,
        Convention::Aapcs32 | Convention::Aapcs64
    )
}

/// The list `given` hands on, or its address, as a call takes it.
pub(super) fn handed(given: &Expr, ctx: &Ctx<'_>) -> String {
    let (by_address, list) = match given {
        Expr::Apply { op, args } => (*op == Operation::VaListAddress, args.first()),
        _ => (false, None),
    };
    let name = ctx
        .variadic
        .zip(list)
        .map_or("varargs", |(plan, list)| plan.name(list));
    if by_address {
        format!("&{name}")
    } else {
        name.to_owned()
    }
}

/// The address a call that takes the list gets, which a list that is a
/// pointer holds.
pub(super) fn address(given: &Expr, ctx: &Ctx<'_>) -> String {
    let bits = u32::from(vlk_arch::arch::pointer_bits(ctx.isa));
    let handed = handed(given, ctx);
    if is_structure(ctx.ir) && !handed.starts_with('&') {
        format!("*(uint{bits}_t *)&{handed}")
    } else {
        format!("(uint{bits}_t){handed}")
    }
}

/// What a cast makes the pointer from that a call takes for the list.
pub(super) fn pointer(given: &Expr, ctx: &Ctx<'_>) -> String {
    let handed = handed(given, ctx);
    if is_structure(ctx.ir) && !handed.starts_with('&') {
        format!("(uintptr_t){}", address(given, ctx))
    } else {
        handed
    }
}

/// The names of the lists `ir` sets up, when it has `va_start`.
pub(super) fn plan(ir: &FunctionIr, names: &mut Names<'_>) -> Option<Plan> {
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let saves = |stmt: &&Stmt| {
        matches!(&stmt.kind, StmtKind::Machine { instruction: MachineInstruction::VaStart(start), .. }
            if !start.again)
    };
    let mut lists: Vec<(i64, String)> = Vec::new();
    for list in stmts().filter(saves).chain(stmts()).filter_map(started) {
        let at = place(list);
        if !lists.iter().any(|(known, _)| *known == at) {
            lists.push((at, super::vacant_name("varargs", names)));
        }
    }
    if lists.is_empty() {
        return None;
    }
    Some(Plan {
        lists,
        left: open_at_returns(ir).iter().map(place).collect(),
        result: super::vacant_name("variadic_result", names),
        prefix: prefix(ir),
        last: match ir.declaration.stack_params.last() {
            Some(param) => param.name.clone(),
            None => ir.declaration.params.last()?.name.clone(),
        },
    })
}

/// `va_arg` on the list at `list` for the argument `arg` reads into `dest`: a double, the
/// pointer `dest` is declared as, or a signed integer of its width, as the default argument
/// promotions leave an integer argument.
fn value(arg: Arg, list: &Expr, dest: Option<RegRef>, ctx: &Ctx<'_>) -> Printed {
    let name = ctx.variadic.map_or("varargs", |plan| plan.name(list));
    let pointer = dest.and_then(|dest| ctx.known(dest.index).pointer.as_ref());
    if let Some(ty) = pointer.filter(|_| !arg.float && arg.width == pointer_bytes(ctx.isa)) {
        // `va_arg` puts a `*` after the type, which that of a function's address has no place for.
        let written = ty.to_string();
        let written = written.trim_end();
        let text = if written.ends_with('*') {
            format!("va_arg({name}, {written})")
        } else {
            format!("({written})va_arg({name}, void *)")
        };
        let target = match ty {
            CType::Pointer(target) => Some(target.as_ref().clone()),
            _ => None,
        };
        return Printed::pointer(text, 13, target);
    }
    let ty = match (arg.float, arg.width, arg.signed) {
        (true, ..) => "double",
        (false, 8, _) => "long long",
        (false, _, true) => "int",
        (false, _, false) => "unsigned int",
    };
    Printed::word(format!("va_arg({name}, {ty})"))
}

/// The argument read, as `dest` holds it.
pub(super) fn read(arg: Arg, list: &Expr, dest: RegRef, ctx: &Ctx<'_>) -> String {
    let value = value(arg, list, Some(dest), ctx).text;
    if arg.float && ctx.known(dest.index).float.is_none() {
        let precision = vlk_types::types::Precision::Double;
        super::expr::float_bits(Printed::float(value, precision, 13), precision).text
    } else {
        value
    }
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
        inputs,
        outputs,
    } = &stmt.kind
    else {
        return None;
    };
    let ([list], [dest]) = (inputs.as_slice(), outputs.as_slice()) else {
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
    // One only copied is read as what holds the copy.
    let copy = match next {
        Node::Stmt(Stmt {
            kind: StmtKind::Assign {
                dest: copy, value, ..
            },
            ..
        }) if *value == Expr::reg(dest.index, 64) => Some(*copy),
        _ => None,
    };
    let captured = value(*arg, list, copy, ctx);
    let value = captured.text.clone();
    let rendered = super::calls::read_in(captured, dest.index, ctx, || {
        let mut rendered = Body::default();
        super::render_node(next, depth, &mut rendered, ctx);
        rendered
    });
    let lines: Vec<_> = rendered.lines.iter().map(|line| line.code.text()).collect();
    super::calls::reads_once(
        lines.iter().map(AsRef::as_ref),
        &value,
        &ctx.register(dest.index, 64),
    )
    .then_some(rendered)
}
