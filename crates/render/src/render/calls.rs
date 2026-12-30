use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use crate::render::expr::Ctx;
use crate::render::int::{ALL, Printed};
use crate::render::lines::{Body, WIDTH};
use crate::render::structure::Node;
use vlk_analysis::analysis::pointer_results;
use vlk_ir::ir::cfg::Liveness;
use vlk_ir::ir::visit::reads_memory;
use vlk_ir::ir::{
    BinOp, Call, CallOutput, Cond, Expr, FunctionIr, ResultRegister, Stmt, StmtKind, VARIABLE_BASE,
};
use vlk_prototypes::prototypes::pointer_slot;
use vlk_types::types::{CType, Precision};

/// The longest call written into a condition, which has other operands to hold.
const CONDITION_CALL: usize = 60;

mod arguments;
pub(super) mod composites;
mod expression;
pub(super) mod formats;
mod open;
mod outputs;
pub(super) mod system;

pub(super) use expression::expression;
pub(super) use open::{Opened, Part, Parts};
pub(super) use outputs::{captured, render, returned};

#[derive(Default)]
pub(super) struct Outputs {
    /// The registers that hold a result of each call, by its address, which nothing reads.
    unread: FxHashSet<(Option<u64>, RegisterIndex)>,
    selector_slots: FxHashMap<RegisterIndex, u64>,
    pub(super) sources: FxHashMap<RegisterIndex, String>,
    pub(super) declarations: Vec<String>,
    /// The array that holds the values of a call while they are assigned, and the most
    /// values a call puts there.
    pub(super) temporary: String,
    most_held: std::cell::Cell<usize>,
    /// The variable that holds what a call returns in each structure, by the number of
    /// its values and its type.
    pub(super) results: std::collections::BTreeMap<(usize, String), String>,
    /// The values each call through a pointer returns, where what follows it uses more
    /// than one or a float.
    sites: pointer_results::Results,
    /// The two values a system call leaves that says in a register of its own that it
    /// failed.
    flagged: Vec<ResultRegister>,
    pub(super) dynamic_target: String,
}

/// Whether a variable holds `results` where more than one word of them is read: a structure
/// or a vector.
fn in_variable(results: &[ResultRegister]) -> bool {
    results.len() > 1 || (results.iter()).any(|result| result.ty.vector_bytes().is_some())
}

impl Outputs {
    /// The declaration of the array the calls share, where one uses it.
    pub(super) fn held_values(&self) -> Option<String> {
        let held = self.most_held.get();
        (held > 0).then(|| format!("uint64_t {}[{held}];", self.temporary))
    }

    /// What is known of the calls of `ir`, which holds those printed.
    pub(super) fn new(
        ir: &FunctionIr,
        liveness: impl FnOnce() -> Arc<Liveness>,
        machine: &[(RegisterIndex, String)],
        goroutine: Option<&super::goroutine::Goroutine>,
        reserved: &mut super::names::Names<'_>,
    ) -> Self {
        let mut outputs = Self::default();
        if !ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        {
            return outputs;
        }
        outputs.temporary = super::vacant_name("call_values", reserved);
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let Some(address) = named_address(stmt, ir.isa)
                && let Some(results) = ir
                    .callee(address)
                    .and_then(|callee| callee.results.as_ref())
            {
                outputs.hold(results, reserved);
            }
        }
        if ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| {
                matches!(
                    stmt.call(),
                    Some(Call {
                        target: None,
                        through: None,
                        ..
                    })
                )
            })
        {
            outputs.dynamic_target = super::vacant_name("vlk_dynamic_call_target", reserved);
        }
        let mut read = FxHashSet::default();
        let cfg = vlk_ir::ir::cfg::Cfg::with_unknown_cases(ir);
        let liveness = liveness();
        for (index, block) in ir.code.blocks.iter().enumerate() {
            if block
                .stmts
                .iter()
                .all(|stmt| stmt.call_outputs().is_empty())
            {
                continue;
            }
            let mut live = liveness.at_end(index);
            for (position, stmt) in block.stmts.iter().enumerate().rev() {
                for output in stmt.call_outputs() {
                    let result = (stmt.at, output.dest.index);
                    let used = match goroutine.filter(|other| other.is(output.dest.index)) {
                        Some(goroutine) => {
                            let at = vlk_ir::ir::cfg::Place {
                                block: index,
                                position,
                            };
                            goroutine.read_after(&ir.code.blocks, &cfg, at)
                        }
                        None => live.contains(output.dest.index),
                    };
                    if used {
                        read.insert(result);
                    } else {
                        outputs.unread.insert(result);
                    }
                }
                live.before(position, stmt);
            }
        }
        outputs.unread.retain(|result| !read.contains(result));
        outputs.sites = pointer_results::read(ir);
        outputs.flagged = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(system::flagged_results)
            .unwrap_or_default();
        let further: Vec<Vec<ResultRegister>> = outputs
            .sites
            .values()
            .chain([&outputs.flagged])
            .filter(|results| !results.is_empty())
            .cloned()
            .collect();
        for results in further {
            outputs.hold(&results, reserved);
        }
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            for output in stmt.call_outputs() {
                if !outputs.used(stmt, output)
                    || goroutine.is_some_and(|goroutine| goroutine.is(output.dest.index))
                    || outputs.sources.contains_key(&output.register)
                {
                    continue;
                }
                if let Some(goroutine) = goroutine.filter(|other| other.is(output.register)) {
                    let read = format!("{}()", goroutine.read);
                    outputs.sources.insert(output.register, read);
                    continue;
                }
                let name = match machine
                    .iter()
                    .find(|(register, _)| *register == output.register)
                {
                    Some((_, name)) => name.clone(),
                    None => {
                        let name = super::variable_name(reserved);
                        outputs.declarations.push(name.clone());
                        name
                    }
                };
                outputs.sources.insert(output.register, name);
            }
        }
        outputs
    }

    pub(super) fn find_selector_slots(&mut self, ir: &FunctionIr) {
        // A parameter is set once by the caller.
        let mut writes: FxHashMap<RegisterIndex, usize> = ir
            .declaration
            .params
            .iter()
            .map(|param| (param.index, 1))
            .collect();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                *writes.entry(register).or_default() += 1;
            }
            if let StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width: 8, .. },
                ..
            } = &stmt.kind
                && dest.width == 64
                && let Expr::Const(slot, _) = addr.as_ref()
            {
                self.selector_slots.insert(dest.index, *slot);
            }
        }
        self.selector_slots
            .retain(|register, _| writes.get(register) == Some(&1));
    }

    fn hold(&mut self, results: &[ResultRegister], reserved: &mut super::names::Names<'_>) {
        if !in_variable(results) {
            return;
        }
        self.results
            .entry((results.len(), super::results::type_name(results)))
            .or_insert_with(|| super::vacant_name("results", reserved));
    }

    pub(super) fn site_results(&self) -> impl Iterator<Item = &[ResultRegister]> {
        self.sites.values().map(Vec::as_slice)
    }

    pub(super) fn flagged_results(&self) -> &[ResultRegister] {
        &self.flagged
    }

    pub(super) fn used(&self, stmt: &Stmt, output: &CallOutput) -> bool {
        !self.unread.contains(&(stmt.at, output.dest.index))
    }
}

pub(super) fn scalar_output<'a>(call: &'a Stmt, ctx: &Ctx<'_>) -> Option<&'a CallOutput> {
    if let Some(output) = composites::scalar_output(call, ctx) {
        return output;
    }
    if let Some([first, ..]) = members(call, ctx).as_deref() {
        let mut outputs = call.call_outputs().iter();
        return outputs.find(|output| output.register == first.register);
    }
    match return_type(call, ctx) {
        Some(_) if returned_bits(call, ctx).is_some() => call.primary_call_output(),
        Some(ty) => vlk_prototypes::prototypes::scalar_call_output(call, ty),
        None => call.primary_call_output(),
    }
}

/// The function type the debug information declares for the pointer `call`
/// goes through.
fn pointer_type<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a vlk_types::types::CType> {
    let at = call.at;
    let Some(Call {
        through: Some(through),
        args,
        ..
    }) = call.call()
    else {
        return None;
    };
    at.and_then(|at| ctx.ir.calls.pointer_calls.get(&at))
        .or_else(|| declared_pointer(through, args.as_ref()?.len(), ctx))
        // Where a structure is returned takes its layout, which the type does not give.
        .filter(|ty| {
            ctx.ir.called_composite(call).is_some()
                || !matches!(ty, CType::Function { ret, .. } if ret.record().is_some())
        })
}

/// The function type `through` is declared to point to, where the call passes what such a
/// function takes and nothing of it goes in a float register.
fn declared_pointer<'a>(
    through: &Expr,
    passed: usize,
    ctx: &'a Ctx<'_>,
) -> Option<&'a vlk_types::types::CType> {
    use vlk_types::types::CType;
    let Expr::Reg { index, .. } = through else {
        return None;
    };
    let CType::Pointer(function) = ctx.known(*index).pointer.as_ref()? else {
        return None;
    };
    let CType::Function {
        params,
        ret,
        variadic: false,
        ..
    } = function.as_ref()
    else {
        return None;
    };
    let word = u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8;
    let in_word =
        |ty: &CType| ty.is_pointer() || ty.integer().is_some_and(|(bits, _)| bits <= word);
    (params.len() == passed && params.iter().all(in_word) && (**ret == CType::Void || in_word(ret)))
        .then_some(function)
}

/// The parameters and result of that type.
fn pointer_function<'a>(
    call: &Stmt,
    ctx: &'a Ctx<'_>,
) -> Option<(&'a [vlk_types::types::CType], &'a vlk_types::types::CType)> {
    match pointer_type(call, ctx)? {
        vlk_types::types::CType::Function { params, ret, .. } => Some((params, ret)),
        _ => None,
    }
}

/// The function `call` names: its address, or the slot that holds it.
pub(super) fn named_address(call: &Stmt, isa: vlk_base::target::Isa) -> Option<u64> {
    let Call {
        target, through, ..
    } = call.call()?;
    match through {
        None => *target,
        Some(through) => pointer_slot(isa, through),
    }
}

/// What a function at one of `addresses` is declared to return where nothing tells: one
/// result register, or two where a call in `ir` takes them as one value.
pub(super) fn undeclared_result(ir: &FunctionIr, addresses: &[u64]) -> vlk_types::types::CType {
    let wide = || {
        let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts.any(|stmt| {
            named_address(stmt, ir.isa).is_some_and(|address| addresses.contains(&address))
                && joins_registers(stmt, ir.isa)
        })
    };
    let one = ir
        .declaration
        .convention
        .results()
        .first()
        .map_or(64, |first| vlk_arch::arch::register_bits(ir.isa, *first));
    if one == 32 && !wide() {
        vlk_types::types::CType::U32
    } else {
        vlk_types::types::CType::U64
    }
}

/// Whether `call` takes two result registers as one value.
fn joins_registers(call: &Stmt, isa: vlk_base::target::Isa) -> bool {
    call.call_outputs()
        .iter()
        .any(|output| output.dest.width > vlk_arch::arch::register_bits(isa, output.register))
}

/// The words of the `long double` that `call` returns on the x87 stack.
pub(super) fn extended_outputs<'a>(call: &'a Stmt, ctx: &Ctx<'_>) -> Option<[&'a CallOutput; 2]> {
    if vlk_arch::arch::x87_registers(ctx.isa).is_empty()
        || !return_type(call, ctx).is_some_and(CType::is_long_double)
    {
        return None;
    }
    x87_outputs(call)
}

/// The words of st(0), where `call` returns both whole.
fn x87_outputs(call: &Stmt) -> Option<[&CallOutput; 2]> {
    let word = |high| {
        let register = vlk_arch::arch::x86::st(0, high);
        let mut outputs = call.call_outputs().iter();
        outputs.find(|output| output.register == register && output.dest.width == 64)
    };
    Some([word(false)?, word(true)?])
}

/// The precision of a float whose bits the callee returns in integer registers.
pub(super) fn returned_bits(call: &Stmt, ctx: &Ctx<'_>) -> Option<Precision> {
    let callee = ctx.ir.callee(named_address(call, ctx.isa)?)?;
    callee.float_bits.as_ref()?.result
}

fn return_type<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a vlk_types::types::CType> {
    declared_return(call, ctx).or_else(|| {
        // Nothing but the code tells what a call through a pointer returns.
        static LONG_DOUBLE: std::sync::LazyLock<CType> =
            std::sync::LazyLock::new(|| CType::Named("long double".to_owned()));
        (!vlk_arch::arch::x87_registers(ctx.isa).is_empty() && x87_outputs(call).is_some())
            .then(|| &*LONG_DOUBLE)
    })
}

fn declared_return<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a vlk_types::types::CType> {
    let Call {
        target, through, ..
    } = call.call()?;
    if let Some(signature) = ctx.virtual_tables.signature(call, ctx) {
        return Some(&signature.ret);
    }
    match through {
        Some(through) if let Some(slot) = pointer_slot(ctx.isa, through) => ctx
            .symbols
            .import_returns
            .get(&slot)
            .or_else(|| ctx.ir.callee(slot)?.float_return.as_ref()),
        Some(_) => pointer_function(call, ctx).map(|(_, ret)| ret),
        None => {
            let target = target.as_ref()?;
            if let Some(signature) = ctx.ir.callee_composite(*target) {
                return Some(&signature.ret);
            }
            let callee = ctx.ir.callee(*target);
            match ctx.ir.callee_signature(*target) {
                _ if *target == ctx.ir.addr => Some(&ctx.interface.ret_type),
                Some(signature) => Some(&signature.ret),
                None => callee
                    .and_then(|callee| callee.returns.as_ref())
                    .or_else(|| ctx.symbols.function_returns.get(target))
                    .or_else(|| callee?.float_return.as_ref())
                    .or_else(|| {
                        let prototype = callee?.unread.as_ref()?;
                        if !prototype.params.is_empty()
                            || (prototype.ret == vlk_types::types::CType::Void
                                && call
                                    .call_outputs()
                                    .iter()
                                    .any(|output| ctx.call_outputs.used(call, output)))
                        {
                            return None;
                        }
                        Some(&prototype.ret)
                    }),
            }
        }
    }
}

pub(super) fn results<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a [ResultRegister]> {
    let named = named_address(call, ctx.isa);
    if named == Some(ctx.ir.addr) {
        return (!ctx.results.is_empty()).then_some(ctx.results.as_slice());
    }
    let known = named
        .and_then(|address| ctx.ir.callee(address))
        .and_then(|callee| callee.results.as_deref());
    // A callee with a name or a type of its own is declared to return that.
    known.or_else(|| {
        (expression::returns_word(call, ctx) && return_type(call, ctx).is_none())
            .then(|| pointer_results::of(&ctx.call_outputs.sites, call))?
    })
}

/// The values the printed call returns in a structure when a result of it is read.
fn members<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<std::borrow::Cow<'a, [ResultRegister]>> {
    system::flagged_results(call)
        .map(Into::into)
        .or_else(|| results(call, ctx).map(Into::into))
}

pub(super) fn scalar_fusion(call: &Stmt, ctx: &Ctx<'_>) -> Option<vlk_ir::ir::RegRef> {
    let output = scalar_output(call, ctx)
        .or_else(|| composites::member_output(call, ctx).map(|(output, _)| output))?;
    if !matches!(output.dest.width, 32 | 64)
        || ctx
            .known(output.dest.index)
            .declared
            .is_some_and(|declared| declared.integer && !matches!(declared.bits, 8 | 16 | 32 | 64))
        || returned_bits(call, ctx).is_none()
            && return_type(call, ctx).and_then(CType::precision).is_some()
        || members(call, ctx).is_some_and(|results| results[0].ty.precision().is_some())
        || call
            .preserved_output_sources()
            .any(|(index, _)| call.call_outputs()[index] == *output)
        || call.call_outputs().iter().any(|other| {
            other != output
                && ctx.call_outputs.used(call, other)
                && !identity_output(call, other, ctx)
        })
    {
        return None;
    }
    Some(output.dest)
}

/// Whether anything the callee returns is read; the goroutine it leaves is no result.
fn returns_used(call: &Stmt, ctx: &Ctx<'_>) -> bool {
    let goroutine = |output: &CallOutput| {
        let goroutine = ctx.goroutine.as_ref();
        goroutine.is_some_and(|goroutine| goroutine.is(output.dest.index))
    };
    call.call_outputs().iter().any(|output| {
        ctx.call_outputs.used(call, output)
            && !identity_output(call, output, ctx)
            && !goroutine(output)
    })
}

fn identity_output(call: &Stmt, output: &CallOutput, ctx: &Ctx<'_>) -> bool {
    if output.dest.width != 64 {
        return false;
    }
    let preserved = call
        .preserved_output_sources()
        .find(|(index, _)| call.call_outputs()[*index] == *output);
    let void_clobber =
        return_type(call, ctx) == Some(&vlk_types::types::CType::Void) && preserved.is_none();
    if void_clobber
        && ctx
            .known(output.dest.index)
            .declared
            .is_some_and(|ty| ty.param)
    {
        return true;
    }
    let source = preserved.map(|(_, register)| ctx.register(register, 64));
    let returned = || {
        scalar_output(call, ctx) == Some(output)
            || members(call, ctx).is_some_and(|results| {
                (results.iter()).any(|result| result.slots(ctx.isa).contains(&output.register))
            })
            || composites::returns_in(call, output.register, ctx)
    };
    if source.is_none() && returned() {
        return false;
    }
    let source = source
        .as_ref()
        .or_else(|| ctx.call_outputs.sources.get(&output.register));
    let target = ctx.register(output.dest.index, 64);
    source == Some(&target)
        && !call.call_outputs().iter().any(|other| {
            other != output && ctx.register(other.dest.index, other.dest.width) == target
        })
}

pub(super) fn read_once(nodes: &[Node]) -> FxHashSet<RegisterIndex> {
    crate::render::structure::node::read_counts(nodes)
        .into_iter()
        .filter(|(_, count)| *count == 1)
        .map(|(register, _)| register)
        .collect()
}

/// `call` written into `next` when that is the one reader of its result. No other part
/// of `next` reads memory, so the evaluation order C leaves open does not matter.
///
/// The head of an `if` alone decides: printing the branches for a refused call as well
/// would double the work with each `if` nested in another.
pub(super) fn call_in_reader(
    call: &Stmt,
    next: &Node,
    depth: usize,
    ctx: &Ctx<'_>,
) -> Option<Body> {
    if !matches!(call.call(), Some(Call { args: Some(_), .. })) {
        return None;
    }
    let result = scalar_fusion(call, ctx)?;
    let dest = result.index;
    if dest < VARIABLE_BASE || !ctx.read_once.contains(&dest) {
        return None;
    }
    let declared = ctx.known(dest).declared?;
    if !declared.integer {
        return None;
    }
    let is_result_or_masked_result = |expr: &Expr| match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => {
            *lhs.as_ref() == Expr::reg(dest, result.width)
        }
        _ => *expr == Expr::reg(dest, result.width),
    };
    let do_not_read_memory = |exprs: &[&Expr]| exprs.iter().all(|expr| !reads_memory(expr));
    // All operands are evaluated, and none can access memory or fault before
    // the call. Keep conditional evaluation and unmodeled operations separate.
    fn arithmetic(expr: &Expr) -> bool {
        match expr {
            Expr::Reg { .. } | Expr::Const(..) => true,
            Expr::SignExtend { value, .. } => arithmetic(value),
            Expr::Bin { op, lhs, rhs, .. }
                if !matches!(op, BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU) =>
            {
                arithmetic(lhs) && arithmetic(rhs)
            }
            _ => false,
        }
    }
    let reads_result =
        |expr: &Expr| vlk_ir::ir::visit::count_register(expr, dest) == 1 && arithmetic(expr);
    let condition = match next {
        Node::Stmt(stmt)
            if let Some(Call {
                through,
                args: Some(args),
                ..
            }) = stmt.call() =>
        {
            let at = args.iter().position(is_result_or_masked_result)?;
            let others: Vec<&Expr> = through
                .iter()
                .chain(
                    args.iter()
                        .enumerate()
                        .filter(|(position, _)| *position != at)
                        .map(|(_, arg)| arg),
                )
                .collect();
            if !do_not_read_memory(&others) {
                return None;
            }
            false
        }
        Node::Stmt(Stmt {
            kind: StmtKind::Store { addr, value, .. },
            ..
        }) if is_result_or_masked_result(value) && do_not_read_memory(&[addr]) => false,
        Node::Stmt(
            Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            }
            | Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            },
        ) if is_result_or_masked_result(value) || reads_result(value) => false,
        Node::If {
            cond: Cond::Eq | Cond::Ne,
            lhs,
            rhs,
            ..
        } if (is_result_or_masked_result(lhs) && do_not_read_memory(&[rhs]))
            || (is_result_or_masked_result(rhs) && do_not_read_memory(&[lhs])) =>
        {
            true
        }
        _ => return None,
    };
    if !super::via_comment(call, ctx).is_empty() {
        return None;
    }
    let captured = captured(call, ctx)?;
    if condition && length(&captured.text, ctx) > CONDITION_CALL {
        return None;
    }
    // A byte or halfword kept from a call not known to return it reads
    // better through its variable than through a cast.
    let returns = match composites::member_output(call, ctx) {
        Some((_, leaf)) => leaf.ty.integer(),
        None => return_type(call, ctx).and_then(vlk_types::types::CType::integer),
    };
    let cast = declared.bits < 32 && returns != Some((declared.bits, declared.signed));
    let value = expression(call, ctx);
    let cast_text = cast.then(|| {
        captured
            .clone()
            .cast(declared.bits, declared.signed, ALL)
            .text
    });
    let mut rendered = read_in(captured, dest, ctx, || {
        let mut rendered = Body::default();
        match next {
            Node::If {
                cond,
                width,
                lhs,
                rhs,
                at,
                ..
            } => {
                let test = super::condition(*cond, *width, lhs, rhs, ctx);
                rendered.line(depth, format!("if ({test}) {{"), *at);
            }
            _ => super::render_node(next, depth, &mut rendered, ctx),
        }
        rendered
    });
    let first = rendered.lines.first()?.code.text();
    if !reads_once([first.as_ref()], &value, &ctx.register(dest, 64))
        || rendered.lines.len() > 1
        || length(&first, ctx) > WIDTH
        || cast_text.is_some_and(|cast| first.contains(&cast))
    {
        return None;
    }
    if let Node::If { then, els, .. } = next {
        super::body::render_branches(then, els, depth, &mut rendered, ctx);
    }
    Some(rendered)
}

/// What `render` prints with `captured` read in place of the variable `dest`.
pub(super) fn read_in<T>(
    captured: Printed,
    dest: RegisterIndex,
    ctx: &Ctx<'_>,
    render: impl FnOnce() -> T,
) -> T {
    ctx.fused.replace(Some((dest, captured)));
    let rendered = ctx.memo.paused(render);
    ctx.fused.take();
    rendered
}

/// How long `text` is with the names its variables have where no project names them, so that
/// a name changes nothing but its own places.
fn length(text: &str, ctx: &Ctx<'_>) -> usize {
    let given = ctx.given.iter().map(|(name, usual)| {
        let places = words(text, name).count();
        (places * name.len(), places * usual)
    });
    let (longer, usual) = given.fold((0, 0), |all, one| (all.0 + one.0, all.1 + one.1));
    open::length(text) + usual - longer
}

/// Whether `lines` name `value` just once and `variable`, which holds it,
/// nowhere else.
pub(super) fn reads_once<'a>(
    lines: impl IntoIterator<Item = &'a str>,
    value: &str,
    variable: &str,
) -> bool {
    let mut read = false;
    for text in lines {
        let around = match only_word(text, value) {
            Some(_) if read => return false,
            Some(at) => {
                read = true;
                format!("{}{}", &text[..at], &text[at + value.len()..])
            }
            None if words(text, value).next().is_some() => return false,
            None => text.to_owned(),
        };
        if words(&around, variable).next().is_some() {
            return false;
        }
    }
    read
}

/// Where `word` stands in `line` as a whole word, when it does just once.
pub(super) fn only_word(line: &str, word: &str) -> Option<usize> {
    let mut found = words(line, word);
    let at = found.next()?;
    found.next().is_none().then_some(at)
}

/// Where `word` stands in `line` as a whole word.
fn words<'a>(line: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    let part = |c: char| c.is_ascii_alphanumeric() || c == '_';
    line.match_indices(word)
        .filter(move |(at, _)| {
            !line[..*at].ends_with(part) && !line[at + word.len()..].starts_with(part)
        })
        .map(|(at, _)| at)
}

#[cfg(test)]
mod tests;
