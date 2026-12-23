use super::render_nodes;
use crate::render::lines::{Body, Code};
use crate::render::stmt::assignment;
use crate::render::structure::continues_out;
use crate::render::{Ctx, Node, condition, expr, render_stmt};
use vlk_ir::ir::{BinOp, Cond, Expr, Stmt, StmtKind};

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
    match looped {
        Node::If {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } if els.is_empty()
            && let [looped @ Node::DoWhile { .. }] = then.as_slice() =>
        {
            guarded_for_loop(
                init,
                looped,
                Some((*cond, *width, lhs, rhs)),
                preceding,
                depth,
                ctx,
            )
        }
        _ => guarded_for_loop(init, looped, None, preceding, depth, ctx),
    }
}

/// The same for a loop that `guard` alone leads to, tested after `init`.
pub(super) fn guarded_for_loop(
    init: &Stmt,
    looped: &Node,
    guard: Option<Test<'_>>,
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
        } if let Some((guard, guard_width, a, b)) = guard => {
            let StmtKind::Assign {
                dest,
                value: initial,
                ..
            } = &init.kind
            else {
                return None;
            };
            // A partial write or a load could change the first test or
            // its side effects.
            if dest.width != 64 || !test_operand(initial) {
                return None;
            }
            if !full_reads(lhs, dest.index) || !full_reads(rhs, dest.index) {
                return None;
            }
            let values = [(dest.index, initial.clone())];
            let first_lhs = vlk_ir::ir::visit::substitute_values(lhs.clone(), &values);
            let first_rhs = vlk_ir::ir::visit::substitute_values(rhs.clone(), &values);
            if !test_operand(a)
                || !test_operand(b)
                || !same_test(
                    (*cond, *width, &first_lhs, &first_rhs),
                    (guard, guard_width, a, b),
                    ctx,
                )
            {
                return None;
            }
            (cond, width, lhs, rhs, body)
        }
        Node::DoWhile {
            cond,
            width,
            lhs,
            rhs,
            body,
            ..
        } if first_test(init, *cond, *width, lhs, rhs, preceding, ctx) => {
            (cond, width, lhs, rhs, body)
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
    let Some(counter) = crate::render::naming::roles::counted(init, lhs, rhs, body) else {
        return None;
    };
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
    let test = condition(*cond, *width, lhs, rhs, ctx);
    let mut output = Body::default();
    let heading = match started {
        Some(init) => Code::For {
            init,
            rest: format!("{test}; {step}) {{"),
        },
        None => format!("for (; {test}; {step}) {{").into(),
    };
    output.line(depth, heading, None);
    render_nodes(rest, depth + 1, &mut output, ctx);
    output.line(depth, "}", None);
    Some(output)
}

// Prove the first bottom test from a preceding early-return guard. Walk
// assignments backwards so copied bounds still name the guarded value.
fn first_test(
    init: &Stmt,
    cond: Cond,
    width: u8,
    lhs: &Expr,
    rhs: &Expr,
    preceding: &[Node],
    ctx: &Ctx<'_>,
) -> bool {
    let StmtKind::Assign {
        dest,
        value: initial,
        ..
    } = &init.kind
    else {
        return false;
    };
    if dest.width != 64 || !test_operand(initial) {
        return false;
    }
    if cond == Cond::Ne
        && *lhs == Expr::reg(dest.index, 64)
        && *rhs == Expr::number(0)
        && matches!(initial, Expr::Const(value, _) if *value != 0)
    {
        return true;
    }
    let mut lhs = lhs.clone();
    let mut rhs = rhs.clone();
    let mut assignments = Vec::new();
    for node in preceding.iter().rev() {
        match node {
            Node::Stmt(
                stmt @ Stmt {
                    kind: StmtKind::Assign { .. },
                    ..
                },
            ) => assignments.push(stmt),
            Node::If {
                cond: guard,
                width: guard_width,
                lhs: a,
                rhs: b,
                then,
                els,
                ..
            } if els.is_empty()
                && matches!(
                    then.last(),
                    Some(Node::Stmt(Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    }))
                ) =>
            {
                for stmt in &assignments {
                    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                        return false;
                    };
                    if dest.width != 64 || !test_operand(value) {
                        return false;
                    }
                    if !full_reads(&lhs, dest.index) || !full_reads(&rhs, dest.index) {
                        return false;
                    }
                    let values = [(dest.index, value.clone())];
                    lhs = vlk_ir::ir::visit::substitute_values(lhs, &values);
                    rhs = vlk_ir::ir::visit::substitute_values(rhs, &values);
                }
                if !test_operand(&lhs)
                    || !test_operand(&rhs)
                    || !test_operand(a)
                    || !test_operand(b)
                {
                    return false;
                }
                let inverted = guard.invert();
                if same_test(
                    (cond, width, &lhs, &rhs),
                    (inverted, *guard_width, a, b),
                    ctx,
                ) {
                    return true;
                }
                // A positive bound is nonzero, with either signedness.
                if cond == Cond::Ne {
                    let ((Expr::Const(0, _), bound) | (bound, Expr::Const(0, _))) = (&lhs, &rhs)
                    else {
                        return false;
                    };
                    return matches!(inverted, Cond::Gt | Cond::Hi | Cond::Ne)
                        && *b == Expr::number(0)
                        && same_operand(bound, a, ctx);
                }
                return false;
            }
            _ => return false,
        }
    }
    false
}

type Test<'a> = (Cond, u8, &'a Expr, &'a Expr);

fn same_test(
    (cond, width, lhs, rhs): Test<'_>,
    (guard, guard_width, a, b): Test<'_>,
    ctx: &Ctx<'_>,
) -> bool {
    let same = |cond, lhs, rhs| {
        cond == guard
            && width == guard_width
            && same_operand(lhs, a, ctx)
            && same_operand(rhs, b, ctx)
    };
    if same(cond, lhs, rhs) {
        return true;
    }
    let swapped = match cond {
        Cond::Eq | Cond::Ne => Some(cond),
        Cond::Lt => Some(Cond::Gt),
        Cond::Gt => Some(Cond::Lt),
        Cond::Le => Some(Cond::Ge),
        Cond::Ge => Some(Cond::Le),
        Cond::Hi => Some(Cond::Cc),
        Cond::Cc => Some(Cond::Hi),
        Cond::Cs => Some(Cond::Ls),
        Cond::Ls => Some(Cond::Cs),
        _ => None,
    };
    swapped.is_some_and(|cond| same(cond, rhs, lhs))
}

/// Whether two operands of a test are one value, read at widths that both hold it.
fn same_operand(first: &Expr, second: &Expr, ctx: &Ctx<'_>) -> bool {
    let register = |value: &Expr| match value {
        Expr::Reg { index, width } => Some((*index, *width)),
        _ => None,
    };
    first == second
        || register(first)
            .zip(register(second))
            .is_some_and(|((index, width), (other, narrow))| {
                let (wide, bits) = if width > narrow {
                    (first, narrow)
                } else {
                    (second, width)
                };
                index == other && expr::fits(wide, u32::from(bits), ctx)
            })
}

fn full_reads(expr: &Expr, register: u16) -> bool {
    if let Expr::Reg { index, width } = expr
        && *index == register
    {
        return *width == 64;
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .all(|child| full_reads(child, register))
}

fn test_operand(expr: &Expr) -> bool {
    match expr {
        Expr::Reg { .. } | Expr::Const(..) => true,
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => test_operand(lhs),
        _ => false,
    }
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
