use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use crate::render::expr::Ctx;
use crate::render::structure::node::{Node, for_each_sequence};
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

pub(super) fn fold(ir: &FunctionIr, nodes: &mut Vec<Node>, ctx: &Ctx<'_>) -> bool {
    let Some(mut renamed) = vlk_analysis::passes::copies::redundant_copy_renames(ir) else {
        return false;
    };
    renamed.retain(|dest, source| {
        super::values::plain_register(*dest, ctx)
            && super::values::plain_register(*source, ctx)
            && (super::values::same_type_copy(*dest, &Expr::reg(*source, 64), ctx)
                || ctx
                    .known(*dest)
                    .pointer
                    .as_ref()
                    .is_some_and(|ty| ctx.known(*source).pointer.as_ref() == Some(ty)))
    });
    if renamed.is_empty() {
        return false;
    }
    rewrite(nodes, &renamed);
    true
}

fn rewrite(nodes: &mut Vec<Node>, renamed: &FxHashMap<RegisterIndex, RegisterIndex>) {
    for_each_sequence(nodes, &mut |nodes| {
        nodes.retain_mut(|node| match node {
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, .. },
                ..
            }) if renamed.contains_key(&dest.index) => false,
            Node::Stmt(stmt) => {
                vlk_analysis::passes::coalesce::rename(stmt, renamed);
                true
            }
            node => {
                for operand in node.operands_mut() {
                    vlk_ir::ir::visit::rename_registers(operand, renamed);
                }
                true
            }
        });
    });
}
