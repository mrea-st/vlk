use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use crate::render::structure::Node;
use vlk_ir::ir::frame::MayBeVolatile;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::CType;

pub(in crate::render) fn fold(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    types: Option<&BTreeMap<RegisterIndex, CType>>,
) {
    fold_register_returns(ir, nodes, types);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !vlk_analysis::passes::memory::fixed_private_frame(ir, sp) {
        return;
    }
    let bits = ir
        .declaration
        .ret_type
        .integer()
        .map(|(bits, _)| bits)
        .or_else(|| {
            ir.declaration
                .ret_type
                .precision()
                .map(|precision| u32::from(precision.bits()))
        });
    let Some(bits) = bits else { return };
    walk(nodes, sp, bits, &MayBeVolatile::of(ir));
}

fn fold_register_returns(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    types: Option<&BTreeMap<RegisterIndex, CType>>,
) {
    let Some((bits, _)) = ir.declaration.ret_type.integer() else {
        return;
    };
    if ir.declaration.ret_type.is_bool() {
        return;
    }
    match types {
        Some(types) => fold_copies(ir, nodes, bits, types),
        None => fold_copies(ir, nodes, bits, &vlk_analysis::types::variables::types(ir)),
    }
}

fn fold_copies(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    bits: u32,
    types: &BTreeMap<RegisterIndex, CType>,
) {
    for node in nodes.iter_mut() {
        if let Node::If { then, els, .. } = node {
            fold_copies(ir, then, bits, types);
            fold_copies(ir, els, bits, types);
        }
    }
    if !ends_in_return(nodes) {
        return;
    }
    let mut index = nodes.len();
    while index > 0 && nodes.get(index).is_none_or(only_returns) {
        index -= 1;
        let Node::Stmt(Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        }) = &nodes[index]
        else {
            continue;
        };
        if dest.index < vlk_ir::ir::VARIABLE_BASE
            || u32::from(dest.width) < bits
            || !matches!(value, Expr::Reg { .. } | Expr::Const(..))
            || types
                .get(&dest.index)
                .is_some_and(|ty| ty.integer().is_none() || ty.is_volatile())
        {
            continue;
        }
        if let Expr::Reg { index: source, .. } = value {
            let ty = ir
                .declaration
                .params
                .iter()
                .find(|param| param.index == *source)
                .map(|param| &param.ty)
                .or_else(|| types.get(source));
            if ty.is_none_or(|ty| ty.integer().is_none() || ty.is_volatile()) {
                continue;
            }
        }
        let mut replacement = nodes[index + 1..].to_vec();
        if replace_returns(&mut replacement, dest.index, bits, value) == Some(true) {
            nodes.truncate(index);
            nodes.extend(replacement);
        }
    }
}

/// Whether all paths through `node` only test and return.
fn only_returns(node: &Node) -> bool {
    match node {
        Node::Stmt(stmt) => matches!(stmt.kind, StmtKind::Ret { .. }),
        Node::If { then, els, .. } => then.iter().chain(els).all(only_returns),
        _ => false,
    }
}

fn ends_in_return(nodes: &[Node]) -> bool {
    match nodes.last() {
        Some(Node::Stmt(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        })) => true,
        Some(Node::If { then, els, .. }) => ends_in_return(then) && ends_in_return(els),
        _ => false,
    }
}

// Only return paths may follow the copy, so its source cannot change and
// no label can enter after the definition. The return type truncates it.
fn replace_returns(
    nodes: &mut [Node],
    register: RegisterIndex,
    bits: u32,
    value: &Expr,
) -> Option<bool> {
    let mut replaced = false;
    for node in nodes {
        match node {
            Node::Stmt(Stmt {
                kind: StmtKind::Ret {
                    value: returned, ..
                },
                ..
            }) => {
                let mut inner = &*returned;
                loop {
                    inner = match inner {
                        Expr::Bin {
                            op: BinOp::And,
                            lhs,
                            rhs,
                            ..
                        } if matches!(rhs.as_ref(), Expr::Const(mask, _)
                                if mask & vlk_ir::ir::semantics::mask(bits)
                                    == vlk_ir::ir::semantics::mask(bits)) =>
                        {
                            lhs
                        }
                        Expr::SignExtend { value, width } if u32::from(*width) * 8 >= bits => value,
                        _ => break,
                    };
                }
                if matches!(inner, Expr::Reg { index, width }
                    if *index == register && u32::from(*width) >= bits)
                {
                    *returned = value.clone();
                    replaced = true;
                } else {
                    let mut reads = rustc_hash::FxHashSet::default();
                    vlk_ir::ir::visit::collect_reads(returned, &mut reads);
                    if reads.contains(&register) {
                        return None;
                    }
                }
            }
            Node::If {
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                let mut reads = rustc_hash::FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(lhs, &mut reads);
                vlk_ir::ir::visit::collect_reads(rhs, &mut reads);
                if reads.contains(&register) {
                    return None;
                }
                let changed_then = replace_returns(then, register, bits, value)?;
                let changed_else = replace_returns(els, register, bits, value)?;
                replaced |= changed_then || changed_else;
            }
            _ => return None,
        }
    }
    Some(replaced)
}

fn walk(nodes: &mut Vec<Node>, sp: RegisterIndex, bits: u32, volatile: &MayBeVolatile) {
    for body in nodes.iter_mut().flat_map(Node::bodies_mut) {
        walk(body, sp, bits, volatile);
    }
    let mut index = 0;
    while index + 1 < nodes.len() {
        if let (
            Node::Stmt(Stmt {
                kind: StmtKind::Store {
                    addr, value, width, ..
                },
                ..
            }),
            Node::Stmt(Stmt {
                kind:
                    StmtKind::Ret {
                        value:
                            load @ Expr::Load {
                                addr: read,
                                width: loaded,
                                ..
                            },
                        ..
                    },
                ..
            }),
        ) = (&nodes[index], &nodes[index + 1])
            && read.as_ref() == addr
            && loaded == width
            && matches!(width, 1 | 2 | 4 | 8)
            && u32::from(*width) * 8 == bits
            && vlk_analysis::passes::memory::private_address(addr, *width, sp)
            && !volatile.reads(load)
        {
            // The return type performs the same truncation as the private store.
            nodes[index + 1] = Node::Stmt(Stmt {
                at: match &nodes[index + 1] {
                    Node::Stmt(stmt) => stmt.at,
                    _ => None,
                },
                kind: StmtKind::Ret {
                    instruction: None,
                    value: value.clone(),
                },
            });
            nodes.remove(index);
            continue;
        }
        index += 1;
    }
}
