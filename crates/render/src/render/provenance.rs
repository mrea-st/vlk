use rustc_hash::{FxHashMap, FxHashSet};

use super::{Ctx, Node};
use vlk_ir::ir::{BinOp, Call, Expr, Stmt, StmtKind};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Base {
    Unknown(usize, u16),
    Absolute,
    Frame,
    Heap(usize, bool, Option<u64>),
}

#[derive(Clone, Copy)]
struct Pointer {
    base: Base,
    offset: u64,
    created_at: usize,
}

pub(super) struct Facts {
    values: FxHashMap<u16, Pointer>,
}

impl Facts {
    pub(super) fn preceding(nodes: &[Node], ctx: &Ctx<'_>) -> Self {
        let mut facts = Self {
            values: FxHashMap::default(),
        };
        for node in nodes {
            if let Node::Stmt(stmt) = node {
                let reads = vlk_ir::ir::visit::statement_reads(stmt);
                for index in reads {
                    facts.values.entry(index).or_insert(Pointer {
                        base: Base::Unknown(0, index),
                        offset: 0,
                        created_at: 0,
                    });
                }
            }
        }
        for (&index, &offset) in &ctx.frame_origins {
            facts.values.insert(
                index,
                Pointer {
                    base: Base::Frame,
                    offset: offset as u64,
                    created_at: 0,
                },
            );
        }
        for (position, node) in nodes.iter().enumerate() {
            let time = position + 1;
            match node {
                Node::Stmt(Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    ..
                }) => {
                    let pointer = if dest.width == 64 {
                        facts.pointer(value)
                    } else {
                        None
                    };
                    facts.values.remove(&dest.index);
                    if let Some(pointer) = pointer {
                        facts.values.insert(dest.index, pointer);
                    } else if dest.width == 64 {
                        facts.values.insert(
                            dest.index,
                            Pointer {
                                base: Base::Unknown(time, dest.index),
                                offset: 0,
                                created_at: time,
                            },
                        );
                    }
                }
                Node::Stmt(
                    stmt @ Stmt {
                        kind:
                            StmtKind::Call(Call {
                                target, via, args, ..
                            }),
                        ..
                    },
                ) => {
                    let name = target
                        .and_then(|target| {
                            ctx.symbols
                                .allocator_names
                                .get(&target)
                                .or_else(|| ctx.symbols.original_or_printed_function_name(target))
                        })
                        .or_else(|| {
                            via.as_ref()
                                .and_then(|via| ctx.symbols.import_name(&via.slot))
                        });
                    let allocation = name.and_then(|name| allocation_is_reallocated(name));
                    let size = name.and_then(|name| allocation_size(name, args.as_deref(), &facts));
                    // Other calls may release objects whose addresses remain in registers.
                    if allocation != Some(false) {
                        facts.discard_freshness();
                    }
                    for index in stmt.call_clobbers() {
                        facts.values.remove(&index);
                    }
                    for output in stmt.call_outputs() {
                        facts.values.remove(&output.dest.index);
                    }
                    if let (Some(reallocated), Some(output)) =
                        (allocation, stmt.primary_call_output())
                        && output.dest.width == 64
                    {
                        facts.values.insert(
                            output.dest.index,
                            Pointer {
                                base: Base::Heap(time, reallocated, size),
                                offset: 0,
                                created_at: time,
                            },
                        );
                    }
                }
                Node::Stmt(Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                }) => {}
                Node::If { then, els, .. }
                    if then
                        .iter()
                        .chain(els)
                        .all(|node| matches!(node, Node::Stmt(_))) =>
                {
                    for node in then.iter().chain(els) {
                        let Node::Stmt(stmt) = node else {
                            continue;
                        };
                        if matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Unsupported { .. }) {
                            facts.discard_freshness();
                        }
                        for index in vlk_ir::ir::visit::statement_writes(stmt) {
                            facts.values.remove(&index);
                        }
                    }
                }
                _ => {
                    facts.values.clear();
                    for (&index, &offset) in &ctx.frame_origins {
                        facts.values.insert(
                            index,
                            Pointer {
                                base: Base::Frame,
                                offset: offset as u64,
                                created_at: 0,
                            },
                        );
                    }
                }
            }
        }
        facts
    }

    fn discard_freshness(&mut self) {
        for pointer in self.values.values_mut() {
            pointer.created_at = usize::MAX;
            if let Base::Heap(time, _, size) = pointer.base {
                pointer.base = Base::Heap(time, true, size);
            }
        }
    }

    fn pointer(&self, value: &Expr) -> Option<Pointer> {
        match value {
            Expr::Reg { index, width: 64 } => self.values.get(index).copied(),
            Expr::Const(offset, _) => Some(Pointer {
                base: Base::Absolute,
                offset: *offset,
                created_at: 0,
            }),
            Expr::Bin { op, lhs, rhs, .. } if matches!(op, BinOp::Add | BinOp::Sub) => {
                let Some(mut pointer) = self.pointer(lhs) else {
                    return None;
                };
                let Expr::Const(offset, _) = rhs.as_ref() else {
                    return None;
                };
                pointer.offset = if *op == BinOp::Add {
                    pointer.offset.wrapping_add(*offset)
                } else {
                    pointer.offset.wrapping_sub(*offset)
                };
                Some(pointer)
            }
            _ => None,
        }
    }

    pub(super) fn disjoint(&self, a: &Expr, b: &Expr, bytes: u64, ctx: &Ctx<'_>) -> bool {
        let (Some(a), Some(b)) = (self.pointer(a), self.pointer(b)) else {
            return false;
        };
        if a.base == b.base {
            return a.offset.wrapping_sub(b.offset) >= bytes
                && b.offset.wrapping_sub(a.offset) >= bytes;
        }
        let global = |p: Pointer| p.base == Base::Absolute && ctx.is_data(p.offset, bytes);
        let frame = |p: Pointer| {
            p.base == Base::Frame
                && (p.offset as i64) < 0
                && i64::try_from(bytes)
                    .ok()
                    .and_then(|bytes| (p.offset as i64).checked_add(bytes))
                    .is_some_and(|end| end <= 0)
        };
        let fresh = |heap: Pointer, old: Pointer| match heap.base {
            Base::Heap(time, reallocated, Some(size))
                if heap
                    .offset
                    .checked_add(bytes)
                    .is_some_and(|end| end <= size) =>
            {
                frame(old)
                    || global(old)
                    || (!reallocated && old.created_at < time && old.offset == 0)
            }
            _ => false,
        };
        (global(a) && frame(b)) || (frame(a) && global(b)) || fresh(a, b) || fresh(b, a)
    }
}

pub(super) fn allocation_is_reallocated(name: &str) -> Option<bool> {
    vlk_prototypes::prototypes::effects::lookup(name)
        .and_then(|effects| effects.allocation)
        .map(|allocation| allocation.reallocated)
}

pub(super) fn frame_origins(ir: &vlk_ir::ir::FunctionIr) -> FxHashMap<u16, i64> {
    let mut found = FxHashMap::<u16, Option<i64>>::default();
    vlk_ir::ir::frame::Frame::of(ir).visit(&ir.blocks, |state, _, stmt| {
        for index in vlk_ir::ir::visit::statement_reads(stmt) {
            let offset = state.register(index).stack();
            found
                .entry(index)
                .and_modify(|previous| {
                    if *previous != offset {
                        *previous = None;
                    }
                })
                .or_insert(offset);
        }
    });
    found
        .into_iter()
        .filter_map(|(index, offset)| offset.map(|offset| (index, offset)))
        .collect()
}

fn allocation_size(name: &str, args: Option<&[Expr]>, facts: &Facts) -> Option<u64> {
    let Some(args) = args else {
        return None;
    };
    let constant = |index| match args.get(index).and_then(|arg| facts.pointer(arg)) {
        Some(Pointer {
            base: Base::Absolute,
            offset,
            ..
        }) => Some(offset),
        _ => None,
    };
    use vlk_prototypes::prototypes::effects::{self, SizeRule};
    match effects::lookup(name)?.allocation?.size {
        SizeRule::Product(first, second) => match (constant(first), constant(second)) {
            (Some(count), Some(size)) => count.checked_mul(size),
            _ => None,
        },
        SizeRule::Argument(index) => constant(index),
        SizeRule::Unknown => None,
    }
}

/// The registers a 32-bit target uses as addresses: declared `uintptr_t`
/// so the C reaches the memory they name on any host.
pub(super) fn address_locals(
    ir: &vlk_ir::ir::FunctionIr,
    frame_origins: &FxHashMap<u16, i64>,
) -> FxHashSet<u16> {
    let mut addresses = FxHashSet::default();
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        addresses.extend(frame_origins.keys().copied());
        fn base(expr: &vlk_ir::ir::Expr) -> Option<u16> {
            match expr {
                vlk_ir::ir::Expr::Reg { index, .. } => Some(*index),
                vlk_ir::ir::Expr::Bin {
                    op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub | vlk_ir::ir::BinOp::And,
                    lhs,
                    ..
                } => base(lhs),
                _ => None,
            }
        }
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let vlk_ir::ir::StmtKind::Store { addr, .. } = &stmt.kind {
                addresses.extend(base(addr));
            }
            let mut pending: Vec<&Expr> = stmt.operands().into_iter().collect();
            while let Some(expr) = pending.pop() {
                if let vlk_ir::ir::Expr::Load { addr, .. } = expr {
                    addresses.extend(base(addr));
                }
                pending.extend(vlk_ir::ir::visit::children(expr));
            }
        }
        addresses.extend(computed_from_frame(ir, frame_origins));
    }
    addresses
}

/// The registers that point into the frame or hold what is computed from such an address
/// and an offset, known or not.
fn computed_from_frame(
    ir: &vlk_ir::ir::FunctionIr,
    frame_origins: &FxHashMap<u16, i64>,
) -> FxHashSet<u16> {
    fn points(value: &Expr, pointers: &FxHashSet<u16>) -> bool {
        match value {
            Expr::Reg { index, .. } => pointers.contains(index),
            Expr::Bin { op, lhs, rhs, .. } => match op {
                BinOp::Add => points(lhs, pointers) || points(rhs, pointers),
                BinOp::Sub => points(lhs, pointers) && !points(rhs, pointers),
                BinOp::And => points(lhs, pointers) && matches!(**rhs, Expr::Const(..)),
                _ => false,
            },
            _ => false,
        }
    }
    let mut pointers: FxHashSet<u16> = frame_origins.keys().copied().collect();
    loop {
        let known = pointers.len();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && points(value, &pointers)
            {
                pointers.insert(dest.index);
            }
        }
        if pointers.len() == known {
            return pointers;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocation_effects_preserve_sizes_and_symbol_handling() {
        let facts = Facts {
            values: FxHashMap::default(),
        };
        let args = [
            Expr::number(7),
            Expr::number(11),
            Expr::number(13),
            Expr::number(17),
        ];
        for (name, reallocated, size) in [
            ("___malloc", false, Some(7)),
            ("calloc", false, Some(77)),
            ("realloc", true, Some(11)),
            ("__rustc::__rust_realloc", true, Some(17)),
            ("rdl_realloc", true, Some(17)),
            ("runtime.newobject", false, None),
        ] {
            assert_eq!(allocation_is_reallocated(name), Some(reallocated));
            assert_eq!(allocation_size(name, Some(&args), &facts), size);
        }
        assert_eq!(allocation_is_reallocated("unknown"), None);
        assert_eq!(allocation_size("unknown", Some(&args), &facts), None);
        assert_eq!(allocation_size("malloc", None, &facts), None);
        let overflow = [Expr::number(u64::MAX), Expr::number(2)];
        assert_eq!(allocation_size("calloc", Some(&overflow), &facts), None);
    }
}
