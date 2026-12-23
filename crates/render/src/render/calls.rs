use rustc_hash::{FxHashMap, FxHashSet};

use crate::render::expr::Ctx;
use crate::render::int::{ALL, Printed};
use crate::render::lines::Body;
use crate::render::structure::Node;
use vlk_analysis::analysis::pointer_results;
use vlk_ir::ir::visit::reads_memory;
use vlk_ir::ir::{BinOp, Call, CallOutput, Cond, Expr, FunctionIr, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::CType;

/// The longest statement, without its indentation, a call may be written
/// into.
const LINE: usize = 100;
const CONDITION_CALL: usize = 60;

mod arguments;
pub(super) mod composites;
mod expression;
pub(super) mod formats;
mod outputs;
pub(super) mod system;

pub(super) use expression::expression;
pub(super) use outputs::{captured, render, returned};

#[derive(Default)]
pub(super) struct Outputs {
    /// The registers that hold a result of each call, by its address, which nothing reads.
    unread: FxHashSet<(Option<u64>, u16)>,
    selector_slots: FxHashMap<u16, u64>,
    pub(super) sources: FxHashMap<u16, String>,
    pub(super) declarations: Vec<String>,
    /// The array that holds the values of a call while they are assigned, and the most
    /// values a call puts there.
    pub(super) temporary: String,
    most_held: std::cell::Cell<usize>,
    /// The variable that holds what a call returns in a structure of each
    /// number of values.
    pub(super) results: std::collections::BTreeMap<usize, String>,
    /// How many values each call through a pointer returns, where what follows it uses
    /// more than one.
    sites: pointer_results::Counts,
    pub(super) dynamic_target: String,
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
        machine: &[(u16, String)],
        reserved: &mut super::names::Names<'_>,
    ) -> Self {
        let mut outputs = Self::default();
        if !ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        {
            return outputs;
        }
        outputs.temporary = super::vacant_name("call_values", reserved);
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Call(Call {
                target: Some(target),
                through: None,
                ..
            }) = &stmt.kind
                && let Some(count) = ir.callee(*target).and_then(|callee| callee.results)
                && !outputs.results.contains_key(&count)
            {
                let name = super::vacant_name("results", reserved);
                outputs.results.insert(count, name);
            }
        }
        if ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    target: None,
                    through: None,
                    ..
                })
            )
        }) {
            outputs.dynamic_target = super::vacant_name("vlk_dynamic_call_target", reserved);
        }
        let mut read = FxHashSet::default();
        let liveness = vlk_ir::ir::cfg::Liveness::of(ir);
        for (index, block) in ir.blocks.iter().enumerate() {
            let mut live = liveness.at_end(index);
            for (position, stmt) in block.stmts.iter().enumerate().rev() {
                for output in stmt.call_outputs() {
                    let result = (stmt.origin(), output.dest.index);
                    if live.contains(output.dest.index) {
                        read.insert(result);
                    } else {
                        outputs.unread.insert(result);
                    }
                }
                live.before(position, stmt);
            }
        }
        outputs.unread.retain(|result| !read.contains(result));
        outputs.sites = pointer_results::counts(ir);
        let flagged = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(system::flags_failure)
            .then_some(2);
        for count in outputs.sites.values().copied().chain(flagged) {
            outputs
                .results
                .entry(count)
                .or_insert_with(|| super::vacant_name("results", reserved));
        }
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            for output in stmt.call_outputs() {
                if !outputs.used(stmt, output) || outputs.sources.contains_key(&output.register) {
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
        let mut writes = FxHashMap::<u16, usize>::default();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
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

    pub(super) fn site_results(&self) -> impl Iterator<Item = usize> + '_ {
        self.sites.values().copied()
    }

    pub(super) fn used(&self, stmt: &Stmt, output: &CallOutput) -> bool {
        !self.unread.contains(&(stmt.origin(), output.dest.index))
    }
}

pub(super) fn scalar_output<'a>(call: &'a Stmt, ctx: &Ctx<'_>) -> Option<&'a CallOutput> {
    if let Some(output) = composites::scalar_output(call, ctx) {
        return output;
    }
    match return_type(call, ctx) {
        Some(ty) => vlk_prototypes::prototypes::scalar_call_output(call, ty),
        None => call.primary_call_output(),
    }
}

/// The function type the debug information declares for the pointer `call`
/// goes through.
fn pointer_type<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a vlk_types::types::CType> {
    let Stmt {
        at: Some(at),
        kind: StmtKind::Call(Call {
            through: Some(_), ..
        }),
    } = call
    else {
        return None;
    };
    ctx.ir.pointer_calls.get(at)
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
fn named_address(call: &Stmt, isa: vlk_base::target::Isa) -> Option<u64> {
    let StmtKind::Call(Call {
        target, through, ..
    }) = &call.kind
    else {
        return None;
    };
    match through {
        None => *target,
        Some(Expr::Load { addr, width, .. }) if *width == vlk_arch::arch::pointer_bytes(isa) => {
            match addr.as_ref() {
                Expr::Const(slot, _) => Some(*slot),
                _ => None,
            }
        }
        Some(_) => None,
    }
}

/// What a function at one of `addresses` is declared to return where nothing tells: one
/// result register, or two where a call in `ir` takes them as one value.
pub(super) fn undeclared_result(ir: &FunctionIr, addresses: &[u64]) -> vlk_types::types::CType {
    let bits = |register| vlk_arch::arch::register_bits(ir.isa, register);
    let wide = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        named_address(stmt, ir.isa).is_some_and(|address| addresses.contains(&address))
            && stmt
                .call_outputs()
                .iter()
                .any(|output| output.dest.width > bits(output.register))
    });
    let one = ir
        .convention
        .results()
        .first()
        .map_or(64, |first| bits(*first));
    if one == 32 && !wide {
        vlk_types::types::CType::U32
    } else {
        vlk_types::types::CType::U64
    }
}

fn return_type<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a vlk_types::types::CType> {
    let StmtKind::Call(Call {
        target, through, ..
    }) = &call.kind
    else {
        return None;
    };
    if let Some(signature) = ctx.virtual_tables.signature(call, ctx) {
        return Some(&signature.ret);
    }
    match through {
        Some(Expr::Load { addr, width, .. })
            if *width == vlk_arch::arch::pointer_bytes(ctx.isa)
                && let Expr::Const(slot, _) = addr.as_ref() =>
        {
            ctx.symbols
                .import_returns
                .get(slot)
                .or_else(|| ctx.ir.callee(*slot)?.float_return.as_ref())
        }
        Some(_) => pointer_function(call, ctx).map(|(_, ret)| ret),
        None => {
            let Some(target) = target else {
                return None;
            };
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

pub(super) fn results(call: &Stmt, ctx: &Ctx<'_>) -> Option<usize> {
    let target = match &call.kind {
        StmtKind::Call(Call {
            target: Some(target),
            through: None,
            ..
        }) => target,
        StmtKind::Call(_) => {
            // A callee with a name or a type of its own is declared to return that.
            if !expression::returns_word(call, ctx) || return_type(call, ctx).is_some() {
                return None;
            }
            return pointer_results::count(&ctx.call_outputs.sites, call);
        }
        _ => return None,
    };
    if *target == ctx.ir.addr {
        return (ctx.results > 0).then_some(ctx.results);
    }
    ctx.ir.callee(*target)?.results
}

/// How many values the printed call returns in a structure when a result of it is read.
fn members(call: &Stmt, ctx: &Ctx<'_>) -> Option<usize> {
    if system::flags_failure(call) {
        Some(2)
    } else {
        results(call, ctx)
    }
}

pub(super) fn scalar_fusion(call: &Stmt, ctx: &Ctx<'_>) -> Option<vlk_ir::ir::RegRef> {
    let Some(output) = scalar_output(call, ctx) else {
        return None;
    };
    if !matches!(output.dest.width, 32 | 64)
        || ctx
            .declared
            .get(&output.dest.index)
            .is_some_and(|declared| declared.integer && !matches!(declared.bits, 8 | 16 | 32 | 64))
        || return_type(call, ctx).and_then(CType::precision).is_some()
        || call
            .preserved_output_sources()
            .iter()
            .any(|(index, _)| call.call_outputs()[*index] == *output)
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

fn identity_output(call: &Stmt, output: &CallOutput, ctx: &Ctx<'_>) -> bool {
    if output.dest.width != 64 {
        return false;
    }
    let preserved = call.preserved_output_sources();
    let void_clobber = return_type(call, ctx) == Some(&vlk_types::types::CType::Void)
        && !preserved
            .iter()
            .any(|(index, _)| call.call_outputs()[*index] == *output);
    if void_clobber
        && ctx
            .declared
            .get(&output.dest.index)
            .is_some_and(|ty| ty.param)
    {
        return true;
    }
    let source = preserved
        .iter()
        .find(|(index, _)| call.call_outputs()[*index] == *output)
        .map(|(_, register)| ctx.register(*register, 64));
    let returned = || {
        scalar_output(call, ctx) == Some(output)
            || members(call, ctx)
                .zip(system::position(call, output))
                .is_some_and(|(count, position)| position < count)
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

pub(super) fn read_once(nodes: &[Node]) -> FxHashSet<u16> {
    crate::render::structure::node::read_counts(nodes)
        .into_iter()
        .filter(|(_, count)| *count == 1)
        .map(|(register, _)| register)
        .collect()
}

/// `call` written into `next` when that is the one reader of its result. No other part
/// of `next` reads memory, so the evaluation order C leaves open does not matter.
pub(super) fn call_in_reader(
    call: &Stmt,
    next: &Node,
    depth: usize,
    ctx: &Ctx<'_>,
) -> Option<Body> {
    if !matches!(&call.kind, StmtKind::Call(Call { args: Some(_), .. })) {
        return None;
    }
    let Some(result) = scalar_fusion(call, ctx) else {
        return None;
    };
    let dest = result.index;
    if dest < VARIABLE_BASE || !ctx.read_once.contains(&dest) {
        return None;
    }
    let Some(declared) = ctx.declared.get(&dest) else {
        return None;
    };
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
        Node::Stmt(Stmt {
            kind:
                StmtKind::Call(Call {
                    through,
                    args: Some(args),
                    ..
                }),
            ..
        }) => {
            let Some(at) = args.iter().position(is_result_or_masked_result) else {
                return None;
            };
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
    let Some(captured) = captured(call, ctx) else {
        return None;
    };
    if condition && captured.text.len() > CONDITION_CALL {
        return None;
    }
    // A byte or halfword kept from a call not known to return it reads
    // better through its variable than through a cast.
    let returns = return_type(call, ctx).and_then(vlk_types::types::CType::integer);
    let cast = declared.bits < 32 && returns != Some((declared.bits, declared.signed));
    let value = expression(call, ctx);
    let cast_text = cast.then(|| {
        captured
            .clone()
            .cast(declared.bits, declared.signed, ALL)
            .text
    });
    let rendered = read_in(captured, dest, ctx, || {
        let mut rendered = Body::default();
        super::render_node(next, depth, &mut rendered, ctx);
        rendered
    });
    let first = rendered.lines.first()?.code.text();
    if !reads_once([first.as_ref()], &value, &ctx.register(dest, 64))
        || (!condition && rendered.lines.len() > 1)
        || first.len() > LINE
        || cast_text.is_some_and(|cast| first.contains(&cast))
    {
        return None;
    }
    Some(rendered)
}

/// What `render` prints with `captured` read in place of the variable `dest`.
pub(super) fn read_in<T>(
    captured: Printed,
    dest: u16,
    ctx: &Ctx<'_>,
    render: impl FnOnce() -> T,
) -> T {
    ctx.fused.replace(Some((dest, captured)));
    let rendered = ctx.memo.paused(render);
    ctx.fused.take();
    rendered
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
    let Some(at) = found.next() else {
        return None;
    };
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
