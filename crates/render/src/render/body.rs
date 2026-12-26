mod loops;

use super::lines::{Body, Code};
use super::stmt::Assignment;
use super::{
    Call, Ctx, Expr, Node, Stmt, StmtKind, calls, condition, conformed, expr, int, narrow_write,
    render_stmt, type_of,
};
use vlk_ir::ir::visit::{count_register, reads_memory};

/// The `case` labels of a switch whose index C reads as `ty`: three or more consecutive
/// values read as one range, `case 2 ... 9`, and a value with the top bit of that type set
/// is written as the negative number it converts from.
pub(super) fn case_labels(values: &[i64], ty: super::int::Int) -> Vec<String> {
    let signed = ty.signed;
    let mask = vlk_ir::ir::semantics::mask(ty.bits);
    let mut sorted: Vec<i64> = values
        .iter()
        .map(|&value| {
            if (signed || ty.bits == 32) && value as u64 & mask == value as u64 {
                vlk_ir::ir::semantics::sign_extend(value as u64, ty.bits) as i64
            } else {
                value
            }
        })
        .collect();
    sorted.sort_unstable();
    let mut labels = Vec::new();
    let mut start = 0;
    while start < sorted.len() {
        let mut end = start;
        while end + 1 < sorted.len()
            && sorted[end].checked_add(1) == Some(sorted[end + 1])
            && (signed || sorted[end] != -1)
        {
            end += 1;
        }
        if end - start >= 2 {
            labels.push(format!("case {} ... {}", sorted[start], sorted[end]));
        } else {
            labels.extend(
                sorted[start..=end]
                    .iter()
                    .map(|value| format!("case {value}")),
            );
        }
        start = end + 1;
    }
    labels
}

fn merged_effect_origin(nodes: &[Node]) -> Option<u64> {
    let stores = nodes.iter().any(|node| {
        matches!(
            node,
            Node::Stmt(Stmt {
                kind: StmtKind::Store { .. },
                ..
            })
        )
    });
    let mut at = None;
    for node in nodes {
        let Node::Stmt(stmt) = node else {
            return None;
        };
        if stores && !matches!(&stmt.kind, StmtKind::Store { .. }) {
            continue;
        }
        let origin = stmt.at?;
        if at.is_some_and(|at| at != origin) {
            return None;
        }
        at = Some(origin);
    }
    at
}

pub(super) fn render_nodes(nodes: &[Node], depth: usize, out: &mut Body, ctx: &Ctx<'_>) {
    let mut index = 0;
    while index < nodes.len() {
        if let (Node::Stmt(stmt), Some(next)) = (&nodes[index], nodes.get(index + 1))
            && let Some(text) = super::machine::in_condition(stmt, next, depth, ctx)
                .or_else(|| super::variadic::in_reader(stmt, next, depth, ctx))
        {
            out.append(text);
            index += 2;
            continue;
        }
        if let Some((count, text)) = super::aggregates::render(&nodes[index..], ctx)
            .or_else(|| super::transfers::render(&nodes[index..], ctx))
        {
            let origin = merged_effect_origin(&nodes[index..index + count]);
            out.statement(depth, Body::of_text(&text), origin);
            index += count;
            continue;
        }
        if let Some(count) = compare_exchange(&nodes[index..], depth, out, ctx) {
            index += count;
            continue;
        }
        if let Some(count) = unsupported_run(&nodes[index..], depth, out) {
            index += count;
            continue;
        }
        if let Some(next) = counted_loop(nodes, index, depth, out, ctx) {
            index = next;
            continue;
        }
        if let Some(count) = call_with_reader(&nodes[index..], depth, out, ctx) {
            index += count;
            continue;
        }
        if let (
            Some(Node::Stmt(
                call @ Stmt {
                    kind: StmtKind::Call(_),
                    ..
                },
            )),
            Some(next),
        ) = (nodes.get(index), nodes.get(index + 1))
            && let Some(text) = calls::call_in_reader(call, next, depth, ctx)
        {
            out.append(text);
            index += 2;
            continue;
        }
        render_node(&nodes[index], depth, out, ctx);
        index += 1;
    }
}

/// Prints a compare-and-exchange at the head of `nodes`: the old value
/// read, and the new one stored in its place when the old one was the
/// expected one. Returns the number of nodes printed.
fn compare_exchange(nodes: &[Node], depth: usize, out: &mut Body, ctx: &Ctx<'_>) -> Option<usize> {
    let (
        Some(Node::Stmt(Stmt {
            kind:
                StmtKind::Assign {
                    dest,
                    value:
                        loaded @ Expr::Load {
                            addr,
                            width,
                            signed: false,
                        },
                    ..
                },
            ..
        })),
        Some(Node::Stmt(Stmt {
            kind:
                StmtKind::Store {
                    addr: stored,
                    width: stored_width,
                    value:
                        Expr::Select {
                            cond: vlk_ir::ir::Cond::Eq,
                            width: compared,
                            lhs,
                            rhs: expected,
                            then: replacement,
                            els,
                        },
                    ..
                },
            ..
        })),
    ) = (nodes.first(), nodes.get(1))
    else {
        return None;
    };
    let bits = u32::from(*width) * 8;
    let whole = |expr: &Expr| {
        matches!(expr, Expr::Reg { index, width }
            if *index == dest.index && u32::from(*width) >= bits)
    };
    let reads_old = |expr: &Expr| count_register(expr, dest.index) > 0;
    if stored != addr.as_ref()
        || stored_width != width
        || u32::from(*compared) < bits
        || expr::copy_address(addr, *width, ctx).is_some()
        || !expr::fits(expected, bits, ctx)
        || !whole(lhs)
        || !whole(els)
        || [addr.as_ref(), expected, replacement]
            .into_iter()
            .any(reads_old)
    {
        return None;
    }
    let address = format!(
        "({} *){}",
        type_of(*width, false),
        expr::print_value_at(addr, ctx, 64, false)
            .within(12, false)
            .text
    );
    let expected = expr::print_value_at(expected, ctx, bits, false).address_integer();
    let replacement = expr::print_value_at(replacement, ctx, bits, false).address_integer();
    let call = int::Printed::new(
        format!(
            "__sync_val_compare_and_swap({address}, {}, {})",
            expected.text, replacement.text
        ),
        int::Int::promoted(bits, false),
        int::ALL,
        13,
    );
    let pointer = ctx.known(dest.index).pointer.as_ref();
    let value = narrow_write(
        dest.index,
        dest.width,
        conformed(loaded, call, pointer, ctx).text,
        ctx,
    );
    let assignment = Assignment::plain(
        ctx.register(dest.index, dest.width),
        int::Printed::opaque(value, 0),
    );
    out.line(depth, assignment, merged_effect_origin(&nodes[..2]));
    Some(2)
}

/// Prints consecutive instructions the lifter could not model as one
/// note instead of one comment per instruction. Returns the number of
/// nodes printed.
fn unsupported_run(nodes: &[Node], depth: usize, out: &mut Body) -> Option<usize> {
    let Some(Node::Stmt(Stmt {
        kind: StmtKind::Unsupported { text, .. },
        ..
    })) = nodes.first()
    else {
        return None;
    };
    let origin = nodes.first().and_then(Node::origin);
    let mut merged = text.clone();
    let mut count = 1;
    while let Some(Node::Stmt(Stmt {
        kind: StmtKind::Unsupported { text, .. },
        ..
    })) = nodes.get(count)
    {
        merged.push_str(", ");
        merged.push_str(text);
        count += 1;
    }
    let text = if count > 1 {
        format!("/* unsupported ({count} steps): {merged} */")
    } else {
        format!("/* unsupported: {merged} */")
    };
    out.line(depth, text, origin);
    Some(count)
}

/// Prints a counter set before a loop that tests it and steps it last as
/// a `for`, after the statements between the two. Returns the index of
/// the node after the loop.
fn counted_loop(
    nodes: &[Node],
    index: usize,
    depth: usize,
    out: &mut Body,
    ctx: &Ctx<'_>,
) -> Option<usize> {
    let Node::Stmt(init) = &nodes[index] else {
        return None;
    };
    let mut next = index + 1;
    while let Some(Node::Stmt(
        stmt @ Stmt {
            kind: StmtKind::Assign { .. },
            ..
        },
    )) = nodes.get(next)
    {
        let StmtKind::Assign {
            dest,
            value: Expr::Const(..),
            ..
        } = &init.kind
        else {
            break;
        };
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        if dest.width != 64 || writes.contains(&dest.index) || reads.contains(&dest.index) {
            break;
        }
        next += 1;
    }
    if let Some(looped) = nodes.get(next)
        && let Some(text) = loops::for_loop(init, looped, &nodes[..next], depth, ctx)
    {
        render_nodes(&nodes[index + 1..next], depth, out, ctx);
        out.append(text);
        return Some(next + 1);
    }
    None
}

/// Prints a call and the statement after it as one line, when that
/// statement only takes the call's result. Returns the number of nodes
/// printed.
fn call_with_reader(nodes: &[Node], depth: usize, out: &mut Body, ctx: &Ctx<'_>) -> Option<usize> {
    if let (
        Some(Node::Stmt(
            call @ Stmt {
                kind: StmtKind::Call(_),
                ..
            },
        )),
        Some(Node::Stmt(next)),
    ) = (nodes.first(), nodes.get(1))
        && let Some(code) = fused_call(call, next, ctx)
    {
        let at = match next {
            Stmt {
                at: None,
                kind: StmtKind::Ret { .. },
            } if matches!(
                call.call(),
                Some(Call {
                    kind: vlk_types::types::CallKind::Tail,
                    ..
                })
            ) =>
            {
                call.at
            }
            Stmt {
                at,
                kind: StmtKind::Assign { .. },
            }
            | Stmt {
                at,
                kind: StmtKind::Store { .. },
            }
            | Stmt {
                at,
                kind: StmtKind::Ret { .. },
            } => *at,
            _ => None,
        };
        out.line(depth, code, at);
        out.commented.extend(call.at);
        return Some(2);
    }
    None
}

fn fused_call(call: &Stmt, next: &Stmt, ctx: &Ctx<'_>) -> Option<Code> {
    if let StmtKind::Ret { value, .. } = &next.kind {
        return calls::returned(call, value, ctx)
            .map(|text| format!("{text}{}", via_comment(call, ctx)).into());
    }
    let result = calls::scalar_fusion(call, ctx)?;
    if result.width != 64
        || ctx.known(result.index).float.is_some()
        || ctx
            .known(result.index)
            .declared
            .is_some_and(|declared| declared.bits < 64)
    {
        return None;
    }
    let call_text = calls::captured(call, ctx)?;
    let comment = via_comment(call, ctx);
    let takes = |value: &Expr| *value == Expr::reg(result.index, result.width);
    match &next.kind {
        // C may read what the address loads before it makes the call.
        StmtKind::Store {
            addr,
            value,
            width: 8,
            ..
        } if result.index < vlk_ir::ir::VARIABLE_BASE
            && ctx.read_once.contains(&result.index)
            && takes(value)
            && !reads_memory(addr) =>
        {
            let target = super::stmt::assignment(next, ctx)?.target;
            Some(Code::Assignment(
                Assignment::plain(target, call_text),
                comment,
            ))
        }
        StmtKind::Assign { value, dest, .. }
            if result.index < vlk_ir::ir::VARIABLE_BASE
                && ctx.read_once.contains(&result.index)
                && dest.width == 64
                && takes(value) =>
        {
            let target = super::stmt::assignment(next, ctx)?.target;
            Some(Code::Assignment(
                Assignment::plain(target, call_text),
                comment,
            ))
        }
        _ => None,
    }
}

/// What a call that was or is indirect reads its callee's address from,
/// as a comment after it.
pub(super) fn via_comment(stmt: &Stmt, ctx: &Ctx<'_>) -> String {
    let mut comment = match &stmt.kind {
        StmtKind::Call(call)
            if let Some(target) = &call.target
                && ctx
                    .ir
                    .callee(*target)
                    .is_some_and(|callee| callee.result_address && callee.composite.is_none()) =>
        {
            " /* last argument: result address */".to_owned()
        }
        _ => String::new(),
    };
    let own = stmt
        .at
        .filter(|_| matches!(&stmt.kind, StmtKind::Call(_)))
        .and_then(|at| ctx.symbols.call_comments.get(&at));
    for text in own.into_iter().flatten() {
        comment.push_str(&format!(" /* {text} */"));
    }
    let Some(Call {
        target,
        via: Some(via),
        ..
    }) = stmt.call()
    else {
        return comment;
    };
    let name = |addr: u64| ctx.symbols.function_name(addr);
    comment.push_str(&match target {
        Some(_) => format!(" /* via {} */", via.describe(&name)),
        None => format!(" /* {} */", via.describe(&name)),
    });
    comment
}

#[cfg(test)]
thread_local! {
    /// How many nodes the thread has printed.
    pub(super) static PRINTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) fn render_node(node: &Node, depth: usize, out: &mut Body, ctx: &Ctx<'_>) {
    #[cfg(test)]
    PRINTED.set(PRINTED.get() + 1);
    match node {
        Node::Stmt(stmt) => {
            // A call's own line is the first: what else it returns follows.
            let statement = render_stmt(stmt, ctx).with_comment(&via_comment(stmt, ctx));
            out.statement(depth, statement, stmt.at);
            if stmt.call().is_some() {
                out.commented.extend(stmt.at);
            }
        }
        Node::Label(address) => {
            if let Some(sites) = ctx.landing_pads.get(address) {
                let ranges: Vec<String> = sites
                    .iter()
                    .map(|(start, end)| format!("0x{start:x}-0x{end:x}"))
                    .collect();
                out.line(
                    depth.saturating_sub(1),
                    format!(
                        "/* landing pad: an exception thrown by a call at {} arrives here */",
                        ranges.join(", ")
                    ),
                    None,
                );
            }
            out.line(depth.saturating_sub(1), Code::Label(*address), None);
        }
        Node::If {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            at,
            ..
        } => {
            let head = format!("if ({}) {{", condition(*cond, *width, lhs, rhs, ctx));
            out.line(depth, head, *at);
            render_branches(then, els, depth, out, ctx);
        }
        // A switch whose cases only leave it runs its default when the value
        // is none of them.
        Node::Switch {
            width,
            index,
            arms,
            default: Some(default),
            at,
        } if !arms.is_empty()
            && arms.iter().map(|(values, _)| values.len()).sum::<usize>() <= 4
            && arms
                .iter()
                .all(|(_, body)| matches!(body.as_slice(), [Node::Break { .. }]))
            && let rest = match default.split_last() {
                Some((Node::Break { .. }, rest)) => rest,
                _ => default.as_slice(),
            }
            && !super::structure::breaks_out(rest) =>
        {
            let tests: Vec<String> = arms
                .iter()
                .flat_map(|(values, _)| values)
                .map(|value| {
                    condition(
                        vlk_ir::ir::Cond::Ne,
                        *width,
                        index,
                        &Expr::number(*value as u64),
                        ctx,
                    )
                })
                .collect();
            out.line(depth, format!("if ({}) {{", tests.join(" && ")), *at);
            render_nodes(rest, depth + 1, out, ctx);
            out.line(depth, "}", None);
        }
        Node::Switch {
            width,
            index,
            arms,
            default,
            at,
        } => {
            let printed = expr::switch_index(index, *width, ctx);
            out.line(depth, format!("switch ({}) {{", printed.text), *at);
            for (values, body) in arms {
                for label in case_labels(values, printed.ty) {
                    out.line(depth, Code::Case(label), None);
                }
                render_nodes(body, depth + 1, out, ctx);
                if !super::structure::ends(body) {
                    out.line(depth + 1, "/* fallthrough */", None);
                }
            }
            // Cases taking every value a mask leaves need no default.
            let covered = match index {
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    rhs,
                    ..
                } => match **rhs {
                    Expr::Const(mask, _) => {
                        let values: rustc_hash::FxHashSet<i64> = arms
                            .iter()
                            .flat_map(|(values, _)| values)
                            .copied()
                            .collect();
                        vlk_analysis::ssa::ranges::Fact {
                            zeros: !mask,
                            ones: 0,
                            lo: 0,
                            origin: vlk_ir::ir::Origin::Number,
                            hi: mask,
                        }
                        .values()
                        .all(|value| values.contains(&(value as i64)))
                    }
                    _ => false,
                },
                _ => false,
            };
            if default.is_some() || !covered {
                out.line(depth, Code::Case("default".to_owned()), None);
            }
            match default {
                Some(body) => render_nodes(body, depth + 1, out, ctx),
                None if covered => {}
                // A table with no bounds check: the compiler knew no other
                // value reaches it.
                None => {
                    out.line(depth + 1, "__builtin_unreachable();", None);
                }
            }
            out.line(depth, "}", None);
        }
        Node::Break { at } => {
            out.line(depth, "break;", *at);
        }
        Node::Continue { at } => {
            out.line(depth, "continue;", *at);
        }
        Node::Forever { body } => {
            out.line(depth, "for (;;) {", None);
            render_nodes(body, depth + 1, out, ctx);
            out.line(depth, "}", None);
        }
        Node::While {
            prefix,
            cond,
            width,
            lhs,
            rhs,
            body,
            at,
            ..
        } => {
            if prefix.is_empty() {
                let test = condition(*cond, *width, lhs, rhs, ctx);
                out.line(depth, format!("while ({test}) {{"), *at);
                render_nodes(body, depth + 1, out, ctx);
            } else {
                out.line(depth, "while (true) {", None);
                render_nodes(prefix, depth + 1, out, ctx);
                out.line(
                    depth + 1,
                    format!(
                        "if ({}) break;",
                        condition(cond.invert(), *width, lhs, rhs, ctx)
                    ),
                    *at,
                );
                render_nodes(body, depth + 1, out, ctx);
            }
            out.line(depth, "}", None);
        }
        Node::DoWhile {
            cond,
            width,
            lhs,
            rhs,
            body,
            at,
            ..
        } => {
            let condition = condition(*cond, *width, lhs, rhs, ctx);
            if loops::guards(node, ctx).is_some() {
                out.line(depth, format!("while ({condition}) {{"), *at);
                render_nodes(body, depth + 1, out, ctx);
                out.line(depth, "}", None);
            } else {
                out.line(depth, "do {", None);
                render_nodes(body, depth + 1, out, ctx);
                out.line(depth, format!("}} while ({condition});"), *at);
            }
        }
    }
}

/// What follows the head of an `if`: its `then` side, `els` and the closing brace.
pub(super) fn render_branches(
    then: &[Node],
    mut els: &[Node],
    depth: usize,
    out: &mut Body,
    ctx: &Ctx<'_>,
) {
    render_nodes(then, depth + 1, out, ctx);
    // An `else` holding only another `if` continues the chain.
    while let [
        Node::If {
            cond,
            width,
            lhs,
            rhs,
            then,
            els: rest,
            at,
            ..
        },
    ] = els
    {
        out.line(
            depth,
            format!(
                "}} else if ({}) {{",
                condition(*cond, *width, lhs, rhs, ctx)
            ),
            *at,
        );
        render_nodes(then, depth + 1, out, ctx);
        els = rest;
    }
    if !els.is_empty() {
        out.line(depth, "} else {", None);
        render_nodes(els, depth + 1, out, ctx);
    }
    out.line(depth, "}", None);
}
