use super::render_nodes;
use crate::render::lines::{Body, Code};
use crate::render::stmt::assignment;
use crate::render::structure::continues_out;
use crate::render::{Ctx, Node, condition, render_stmt};
use vlk_analysis::analysis::loop_tests::{Test, held_on_entry};
use vlk_ir::ir::{Cond, Expr, Stmt, StmtKind};

/// `init; while (cond) { body; step; }` as `for (init; cond; step) { body }` when `init`
/// and `step` write the one variable the condition reads, `step` updates it from
/// itself, and no `continue` in the body would skip the step.
pub(super) fn for_loop(
    init: &Stmt,
    looped: &Node,
    preceding: &[Node],
    depth: usize,
    ctx: &Ctx<'_>,
) -> Option<Body> {
    let (cond, width, lhs, rhs, body) = match looped {
        Node::While {
            prefix,
            cond,
            width,
            lhs,
            rhs,
            body,
            ..
        } if prefix.is_empty() => (cond, width, lhs, rhs, body),
        Node::DoWhile {
            cond,
            width,
            lhs,
            rhs,
            body,
            ..
        } if guards(looped, ctx).is_some() => (cond, width, lhs, rhs, body),
        // The loop's own test says what the branch around it says.
        Node::If {
            at,
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
        } if els.is_empty()
            && let [looped @ Node::DoWhile { .. }] = then.as_slice()
            && guards(looped, ctx)
                .is_some_and(|guards| guards.contains(&test(*at, *cond, *width, lhs, rhs))) =>
        {
            return for_loop(init, looped, preceding, depth, ctx);
        }
        _ => return None,
    };
    let Some((Node::Stmt(step), rest)) = body.split_last() else {
        return None;
    };
    if let Some(text) = crate::render::string_loops::render(
        init,
        (*cond, *width, lhs, rhs),
        body,
        preceding,
        depth,
        ctx,
    ) {
        return Some(text);
    }
    let counter = crate::render::naming::roles::counted(init, lhs, rhs, body)?;
    let mut continued;
    let rest = if continues_out(rest) {
        continued = rest.to_vec();
        if !move_continue_steps(&mut continued, step) {
            return None;
        }
        continued.as_slice()
    } else {
        rest
    };
    if let crate::render::naming::roles::NamedPlace::Slot(addr) = counter
        && ctx.named_at(&addr).is_none()
    {
        return None;
    }
    let started = assignment(init, ctx);
    if started.is_none() && !render_stmt(init, ctx).lines.is_empty() {
        return None;
    }
    let step = assignment(step, ctx)?.clause();
    let condition = condition(*cond, *width, lhs, rhs, ctx);
    let mut output = Body::default();
    let heading = match started {
        Some(init) => Code::For {
            init,
            rest: format!("{condition}; {step}) {{"),
        },
        None => format!("for (; {condition}; {step}) {{").into(),
    };
    output.line(depth, heading, None);
    render_nodes(rest, depth + 1, &mut output, ctx);
    output.line(depth, "}", None);
    Some(output)
}

fn test(at: Option<u64>, cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Test {
    Test {
        at,
        cond,
        width,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
    }
}

/// Where the test at the end of `looped` holds as the loop is entered, the branches that
/// lead there exactly then.
pub(super) fn guards<'a>(looped: &Node, ctx: &'a Ctx<'_>) -> Option<&'a [Test]> {
    let Node::DoWhile {
        at,
        cond,
        width,
        lhs,
        rhs,
        ..
    } = looped
    else {
        return None;
    };
    ctx.held_tests
        .get_or_init(|| held_on_entry(ctx.ir))
        .get(&test(*at, *cond, *width, lhs, rhs))
        .map(Vec::as_slice)
}

// A continue may share the for-step only when it has the identical
// register update immediately before it. Nested loops keep their own steps.
fn move_continue_steps(nodes: &mut Vec<Node>, step: &Stmt) -> bool {
    let StmtKind::Assign { dest, value, .. } = &step.kind else {
        return false;
    };
    let mut index = 0;
    while index < nodes.len() {
        match &mut nodes[index] {
            Node::Label(_) => return false,
            Node::Stmt(
                Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Brif { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                },
            ) => {
                return false;
            }
            Node::Continue { .. } => {
                if index == 0
                    || !matches!(&nodes[index - 1],
                    Node::Stmt(Stmt { kind: StmtKind::Assign { dest: other, value: updated, .. }, .. })
                    if other.index == dest.index && other.width == dest.width && updated == value)
                {
                    return false;
                }
                nodes.remove(index - 1);
                index -= 1;
            }
            node @ (Node::If { .. } | Node::Switch { .. }) => {
                if !node
                    .bodies_mut()
                    .all(|body| move_continue_steps(body, step))
                {
                    return false;
                }
            }
            _ => {}
        }
        index += 1;
    }
    true
}
