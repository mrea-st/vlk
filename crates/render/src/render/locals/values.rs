use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use crate::render::expr::Ctx;
use crate::render::structure::Node;
use vlk_ir::ir::visit;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};

/// The most nodes of an expression a value may have to be written where it is read, and of
/// the one it is then part of: a longer one says less than the name of the variable.
const MOVED: usize = 8;
const READER: usize = 16;

pub(in crate::render) fn fold(ir: &FunctionIr, nodes: &mut Vec<Node>, ctx: &Ctx<'_>) -> bool {
    if ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque)
        || ir
            .declaration
            .params
            .iter()
            .map(|param| &param.ty)
            .chain(ir.types.value_types.values())
            .chain(ir.types.members.iter().map(|member| &member.ty))
            .chain(ir.frame.debug_locals.iter().map(|local| &local.ty))
            .chain(ctx.symbols.variable_types.values())
            .any(|ty| ty.is_volatile())
    {
        return false;
    }
    let changed = super::copies::fold(ir, nodes, ctx);
    let once = crate::render::calls::read_once(nodes);
    walk(nodes, ctx, &once) || changed
}

fn walk(nodes: &mut Vec<Node>, ctx: &Ctx<'_>, once: &FxHashSet<RegisterIndex>) -> bool {
    let mut changed = false;
    for body in nodes.iter_mut().flat_map(Node::bodies_mut) {
        changed |= walk(body, ctx, once);
    }
    let mut index = 0;
    while index + 1 < nodes.len() {
        let Node::Stmt(Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        }) = &nodes[index]
        else {
            index += 1;
            continue;
        };
        let supported_width = dest.width == 64
            || matches!(dest.width, 8 | 16 | 32) && unsigned_load_fits(value, dest.width);
        if dest.index < VARIABLE_BASE
            || ctx.extended_values.contains_key(&dest.index)
            || !supported_width
            || !plain_register(dest.index, ctx)
            || !once.contains(&dest.index)
            || vlk_analysis::passes::copies::expr_size(value) > MOVED
        {
            index += 1;
            continue;
        }
        let Node::Stmt(consumer) = &nodes[index + 1] else {
            index += 1;
            continue;
        };
        // Call arguments identify cached output bindings and must stay unchanged.
        if !visit::statement_reads_register(consumer, dest.index)
            || !matches!(
                &consumer.kind,
                StmtKind::Assign { .. } | StmtKind::Store { .. } | StmtKind::Ret { .. }
            )
        {
            index += 1;
            continue;
        }
        let mut consumer = consumer.clone();
        let replaced = if matches!(value, Expr::Load { .. }) {
            load_into_store(&mut consumer, *dest, value, ctx)
        } else {
            (same_type_copy(dest.index, value, ctx)
                || unsigned_register(dest.index, ctx) && unsigned_value(value, ctx))
                && vlk_analysis::passes::copies::substitute(&mut consumer, *dest, value)
        };
        if !replaced
            || consumer
                .operands()
                .into_iter()
                .any(|value| vlk_analysis::passes::copies::expr_size(value) > READER)
        {
            index += 1;
            continue;
        }
        nodes[index + 1] = Node::Stmt(consumer);
        nodes.remove(index);
        changed = true;
    }
    changed
}

fn load_into_store(stmt: &mut Stmt, dest: RegRef, load: &Expr, ctx: &Ctx<'_>) -> bool {
    let StmtKind::Store {
        addr, value, width, ..
    } = &mut stmt.kind
    else {
        return false;
    };
    let Expr::Reg { index, width: read } = value else {
        return false;
    };
    let lossless = unsigned_load_fits(load, dest.width.min(*read));
    if *index != dest.index
        || !matches!(width, 1 | 2 | 4 | 8)
        || (!lossless && u32::from(dest.width.min(*read)) < u32::from(*width) * 8)
        || !ctx.known(*index).declared.is_some_and(|ty| ty.integer)
        || vlk_ir::ir::visit::reads_memory(addr)
        || vlk_ir::ir::visit::faults(addr)
    {
        return false;
    }
    let mut sources = FxHashSet::default();
    visit::collect_reads(addr, &mut sources);
    if sources.iter().any(|source| !plain_register(*source, ctx)) {
        return false;
    }
    // The load still precedes the store. Narrow unsigned loads already zero-extend;
    // otherwise the store's width performs the definition's truncation.
    *value = load.clone();
    true
}

fn unsigned_load_fits(value: &Expr, bits: u8) -> bool {
    match value {
        Expr::Load {
            width: width @ (1 | 2 | 4),
            signed: false,
            ..
        } => u32::from(*width) * 8 <= u32::from(bits),
        _ => false,
    }
}

fn unsigned_register(index: RegisterIndex, ctx: &Ctx<'_>) -> bool {
    plain_register(index, ctx)
        && ctx
            .known(index)
            .declared
            .is_some_and(|ty| ty.integer && ty.bits == 64 && !ty.signed)
}

pub(super) fn plain_register(index: RegisterIndex, ctx: &Ctx<'_>) -> bool {
    !ctx.names.get(&index).is_some_and(|name| {
        name.bytes()
            .any(|byte| !byte.is_ascii_alphanumeric() && byte != b'_')
    })
}

pub(super) fn same_type_copy(dest: RegisterIndex, value: &Expr, ctx: &Ctx<'_>) -> bool {
    let Expr::Reg { index, width: 64 } = value else {
        return false;
    };
    let (Some(dest), Some(source)) = (ctx.known(dest).declared, ctx.known(*index).declared) else {
        return false;
    };
    plain_register(*index, ctx)
        && dest.integer
        && source.integer
        && dest.bits == source.bits
        && dest.signed == source.signed
}

fn unsigned_value(value: &Expr, ctx: &Ctx<'_>) -> bool {
    match value {
        Expr::Reg { index, width: 64 } => unsigned_register(*index, ctx),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0..=63, _)) => unsigned_value(lhs, ctx),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } => {
            let left = unsigned_value(lhs, ctx);
            let right = unsigned_value(rhs, ctx);
            (left || right)
                && (left || matches!(lhs.as_ref(), Expr::Const(..)))
                && (right || matches!(rhs.as_ref(), Expr::Const(..)))
        }
        _ => false,
    }
}
