mod loops;

use super::lines::Body;
use super::{
    BinOp, Call, Ctx, Expr, Node, Stmt, StmtKind, calls, condition, conformed, expr, int,
    narrow_write, render_stmt, type_of,
};

/// The `case` labels for `values`: a run of three or more consecutive values
/// reads as one range, `case 2 ... 9`.
/// The labels of a switch whose index C reads as `ty`: a value with the top
/// bit of that type set is written as the negative number it converts from.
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
        let Some(origin) = stmt.origin() else {
            return None;
        };
        if at.is_some_and(|at| at != origin) {
            return None;
        }
        at = Some(origin);
    }
    at
}

/// Whether the statements up to the next call leave `rax` alone, and the
/// call, whose arguments are known, reads no more of it than `al`.
fn only_vector_count(rest: &[Node]) -> bool {
    for node in rest {
        let Node::Stmt(stmt) = node else {
            return false;
        };
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        match &stmt.kind {
            StmtKind::Call(Call { args: Some(_), .. }) => {
                return !stmt.operands().into_iter().any(|operand| {
                    let mut read = rustc_hash::FxHashSet::default();
                    vlk_ir::ir::visit::collect_reads(operand, &mut read);
                    read.contains(&vlk_arch::arch::RETURN)
                });
            }
            _ if writes.contains(&vlk_arch::arch::RETURN)
                || reads.contains(&vlk_arch::arch::RETURN) =>
            {
                return false;
            }
            StmtKind::Assign { .. } | StmtKind::Store { .. } => {}
            _ => return false,
        }
    }
    false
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
            out.statement(depth, &text, origin);
            index += count;
            continue;
        }
        if let Some(count) = compare_exchange(&nodes[index..], depth, out, ctx) {
            index += count;
            continue;
        }
        if let Some(count) = returned_assignment(&nodes[index..], depth, out, ctx) {
            index += count;
            continue;
        }
        // A call known not to return ends in a trap that is no instruction of
        // its own.
        if let Node::Stmt(Stmt {
            at,
            kind: StmtKind::Trap,
        }) = &nodes[index]
            && index > 0
            && let Node::Stmt(
                call @ Stmt {
                    kind: StmtKind::Call(_),
                    ..
                },
            ) = &nodes[index - 1]
            && (at.is_none() || *at == call.origin())
        {
            index += 1;
            continue;
        }
        if let Some(count) = unsupported_run(&nodes[index..], depth, out) {
            index += count;
            continue;
        }
        // On x86-64, `al` tells a variadic callee how many vector registers
        // carry arguments; setting it is no part of the call as C writes it.
        if ctx.isa == vlk_base::target::Isa::X86_64
            && let Some(Node::Stmt(Stmt {
                kind:
                    StmtKind::Assign {
                        dest,
                        value: Expr::Const(0..=8),
                        ..
                    },
                ..
            })) = nodes.get(index)
            && dest.index == vlk_arch::arch::RETURN
            && only_vector_count(&nodes[index + 1..])
        {
            index += 1;
            continue;
        }
        if let Some(next) = counted_loop(nodes, index, depth, out, ctx) {
            index = next;
            continue;
        }
        // A call whose returned value the next statement takes reads as one
        // expression: `x = f(a)` or `return f(a)`.
        if let (
            Some(Node::Stmt(
                call @ Stmt {
                    kind:
                        StmtKind::Call(Call {
                            target: Some(target),
                            through: None,
                            ..
                        }),
                    ..
                },
            )),
            Some(Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            })),
            Some(Node::Stmt(Stmt {
                at,
                kind: StmtKind::Ret { value: returned },
            })),
        ) = (nodes.get(index), nodes.get(index + 1), nodes.get(index + 2))
            && ctx.callee_signatures.contains_key(target)
            && dest.index >= vlk_ir::ir::VARIABLE_BASE
            && *returned == Expr::reg(dest.index, dest.width)
            && let (Some(stored), Some(result)) = (ctx.declared.get(&dest.index), ctx.returned)
            && stored.integer
            && result.integer
            && stored.bits == result.bits
            && u32::from(dest.width) >= stored.bits
            && let Some(text) = calls::call_in_reader(
                call,
                &Node::Stmt(Stmt {
                    at: *at,
                    kind: StmtKind::Ret {
                        value: value.clone(),
                    },
                }),
                depth,
                ctx,
            )
        {
            out.append(text);
            index += 3;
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
    if stored != addr.as_ref()
        || stored_width != width
        || expr::copy_address(addr, *width, ctx).is_some()
        || !expr::fits(expected, u32::from(*width) * 8, ctx)
        || !matches!(lhs.as_ref(), Expr::Reg { index: read, .. } if *read == dest.index)
        || !matches!(els.as_ref(), Expr::Reg { index: read, .. } if *read == dest.index)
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
    let bits = u32::from(*width) * 8;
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
    let pointer = ctx.pointer_types.get(&dest.index);
    let text = format!(
        "{} = {};",
        ctx.register(dest.index, dest.width),
        narrow_write(
            dest.index,
            dest.width,
            conformed(loaded, call, pointer, ctx).text,
            ctx
        )
    );
    out.line(depth, text, merged_effect_origin(&nodes[..2]));
    Some(2)
}

/// Prints a value assigned only to be returned right away as returned; a
/// constant also through the mask a narrow return puts on it. Returns the
/// number of nodes printed.
fn returned_assignment(
    nodes: &[Node],
    depth: usize,
    out: &mut Body,
    ctx: &Ctx<'_>,
) -> Option<usize> {
    if let (
        Some(Node::Stmt(Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        })),
        Some(Node::Stmt(Stmt {
            at,
            kind: StmtKind::Ret { value: returned },
        })),
    ) = (nodes.first(), nodes.get(1))
        && dest.index >= vlk_ir::ir::VARIABLE_BASE
        && !ctx.void_return
        && let Some(value) = match returned {
            Expr::Reg { index: read, width } if *read == dest.index => (dest.width == *width
                || matches!(value, Expr::Const(c) if dest.width < 64 && *c >> dest.width == 0))
            .then(|| value.clone()),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref(), value) {
                (Expr::Reg { index: read, .. }, Expr::Const(mask), Expr::Const(c))
                    if *read == dest.index =>
                {
                    Some(Expr::Const(c & mask))
                }
                _ => None,
            },
            _ => None,
        }
    {
        let text = render_stmt(
            &Stmt {
                at: *at,
                kind: StmtKind::Ret { value },
            },
            ctx,
        );
        out.statement(depth, &text, *at);
        return Some(2);
    }
    None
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
            value: Expr::Const(_),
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
        && let Some(text) = fused_call(call, next, ctx)
    {
        let at = match next {
            Stmt {
                at: None,
                kind: StmtKind::Ret { .. },
            } if matches!(
                &call.kind,
                StmtKind::Call(Call {
                    kind: vlk_types::types::CallKind::Tail,
                    ..
                })
            ) =>
            {
                call.origin()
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
        out.statement(depth, &text, at);
        return Some(2);
    }
    None
}

fn fused_call(call: &Stmt, next: &Stmt, ctx: &Ctx<'_>) -> Option<String> {
    if let StmtKind::Ret { value, .. } = &next.kind {
        return calls::returned(call, value, ctx)
            .map(|text| format!("{text}{}", via_comment(call, ctx)));
    }
    let Some(result) = calls::scalar_fusion(call, ctx) else {
        return None;
    };
    if result.width != 64
        || ctx.floats.contains_key(&result.index)
        || ctx
            .declared
            .get(&result.index)
            .is_some_and(|declared| declared.bits < 64)
    {
        return None;
    }
    let Some(call_text) = calls::captured(call, ctx) else {
        return None;
    };
    let comment = via_comment(call, ctx);
    let takes = |value: &Expr| *value == Expr::reg(result.index, result.width);
    match &next.kind {
        StmtKind::Store {
            value, width: 8, ..
        } if result.index < vlk_ir::ir::VARIABLE_BASE
            && ctx.read_once.contains(&result.index)
            && takes(value) =>
        {
            let target = super::stmt::assignment(next, ctx)?.target;
            Some(format!("{target} = {};{comment}", call_text.text))
        }
        StmtKind::Assign { value, dest, .. }
            if result.index < vlk_ir::ir::VARIABLE_BASE
                && ctx.read_once.contains(&result.index)
                && dest.width == 64
                && takes(value) =>
        {
            let target = super::stmt::assignment(next, ctx)?.target;
            Some(format!("{target} = {};{comment}", call_text.text))
        }
        _ => None,
    }
}

/// What a call that was or is indirect reads its callee's address from,
/// as a comment after it.
pub(super) fn via_comment(stmt: &Stmt, ctx: &Ctx<'_>) -> String {
    let mut comment = match &stmt.kind {
        StmtKind::Call(Call {
            target: Some(target),
            ..
        }) if ctx.ir.callee_result_addresses.contains(target)
            && !ctx.ir.callee_composites.contains_key(target) =>
        {
            " /* last argument: result address */".to_owned()
        }
        _ => String::new(),
    };
    let own = stmt
        .origin()
        .filter(|_| matches!(&stmt.kind, StmtKind::Call(_)))
        .and_then(|at| ctx.symbols.call_comments.get(&at));
    for text in own.into_iter().flatten() {
        comment.push_str(&format!(" /* {text} */"));
    }
    let StmtKind::Call(Call {
        target,
        via: Some(via),
        ..
    }) = &stmt.kind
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

pub(super) fn render_node(node: &Node, depth: usize, out: &mut Body, ctx: &Ctx<'_>) {
    if let Node::If {
        cond,
        lhs,
        rhs,
        then,
        els,
        at,
    } = node
        && els.is_empty()
        && let [Node::Stmt(init), looped @ Node::DoWhile { .. }] = then.as_slice()
    {
        let guarded = Node::If {
            cond: *cond,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            then: vec![looped.clone()],
            els: Vec::new(),
            at: None,
        };
        if let Some(text) = loops::for_loop(init, &guarded, &[], depth + 1, ctx) {
            out.line(
                depth,
                format!("if ({}) {{", condition(*cond, lhs, rhs, ctx)),
                *at,
            );
            out.append(text);
            out.line(depth, "}", None);
            return;
        }
    }
    match node {
        Node::Stmt(stmt) => {
            // A call's own line is the first: what else it returns follows.
            let mut text = render_stmt(stmt, ctx);
            text.insert_str(
                text.find('\n').unwrap_or(text.len()),
                &via_comment(stmt, ctx),
            );
            out.statement(depth, &text, stmt.origin());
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
            out.line(depth.saturating_sub(1), format!("L_{address:x}:"), None);
        }
        Node::If {
            cond,
            lhs,
            rhs,
            then,
            els,
            at,
        } => {
            out.line(
                depth,
                format!("if ({}) {{", condition(*cond, lhs, rhs, ctx)),
                *at,
            );
            render_nodes(then, depth + 1, out, ctx);
            // An `else` holding only another `if` continues the chain.
            let mut els = els;
            while let [
                Node::If {
                    cond,
                    lhs,
                    rhs,
                    then,
                    els: rest,
                    at,
                },
            ] = els.as_slice()
            {
                out.line(
                    depth,
                    format!("}} else if ({}) {{", condition(*cond, lhs, rhs, ctx)),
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
        // A switch whose cases only leave it runs its default when the value
        // is none of them.
        Node::Switch {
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
                        index,
                        &Expr::Const(*value as u64),
                        ctx,
                    )
                })
                .collect();
            out.line(depth, format!("if ({}) {{", tests.join(" && ")), *at);
            render_nodes(rest, depth + 1, out, ctx);
            out.line(depth, "}", None);
        }
        Node::Switch {
            index,
            arms,
            default,
            at,
        } => {
            let printed = expr::switch_index(index, ctx);
            out.line(depth, format!("switch ({}) {{", printed.text), *at);
            for (values, body) in arms {
                for label in case_labels(values, printed.ty) {
                    out.line(depth, format!("{label}:"), None);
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
                    Expr::Const(mask) => {
                        let values: rustc_hash::FxHashSet<i64> = arms
                            .iter()
                            .flat_map(|(values, _)| values)
                            .copied()
                            .collect();
                        vlk_analysis::ssa::ranges::Fact {
                            zeros: !mask,
                            ones: 0,
                            lo: 0,
                            hi: mask,
                        }
                        .all(|value| values.contains(&(value as i64)))
                    }
                    _ => false,
                },
                _ => false,
            };
            if default.is_some() || !covered {
                out.line(depth, "default:", None);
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
            lhs,
            rhs,
            body,
            at,
        } => {
            if prefix.is_empty() {
                let test = condition(*cond, lhs, rhs, ctx);
                out.line(depth, format!("while ({test}) {{"), *at);
                render_nodes(body, depth + 1, out, ctx);
            } else {
                out.line(depth, "while (true) {", None);
                render_nodes(prefix, depth + 1, out, ctx);
                out.line(
                    depth + 1,
                    format!("if ({}) break;", condition(cond.invert(), lhs, rhs, ctx)),
                    *at,
                );
                render_nodes(body, depth + 1, out, ctx);
            }
            out.line(depth, "}", None);
        }
        Node::DoWhile {
            cond,
            lhs,
            rhs,
            body,
            at,
        } => {
            out.line(depth, "do {", None);
            render_nodes(body, depth + 1, out, ctx);
            out.line(
                depth,
                format!("}} while ({});", condition(*cond, lhs, rhs, ctx)),
                *at,
            );
        }
    }
}
