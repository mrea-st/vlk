use rustc_hash::FxHashSet;

use vlk_arch::arch::mips32::{FP, SP};
use vlk_ir::ir::{BinOp, Expr, Stmt, StmtKind};

/// Optimized code that runs out of registers keeps a jump table's address in a frame
/// slot. Only a read-only data address in a slot at a fixed stack offset, stored on
/// every path before the read and never overwritten, is folded.
pub(crate) fn fold_table_slots(
    image: &vlk_loader::loader::Image,
    blocks: &mut [vlk_ir::ir::Block],
    cases: &FxHashSet<u64>,
    tables: &[(u64, Vec<u64>)],
) -> bool {
    if !blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    }) {
        return false;
    }
    let slot = |addr: &Expr| match addr {
        Expr::Reg { index: SP, .. } => Some(0u64),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index: SP, .. }, Expr::Const(offset)) => Some(*offset),
            _ => None,
        },
        _ => None,
    };
    // Where each block's statements have the stack pointer of the body:
    // past the move that opens the frame, before the one that closes it.
    let mut body: Vec<std::ops::Range<usize>> = Vec::with_capacity(blocks.len());
    let mut opening = None;
    for (index, block) in blocks.iter().enumerate() {
        let mut moves = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if dest.index == SP => {
                    let Expr::Bin { op, lhs, rhs } = value else {
                        return false;
                    };
                    let (Expr::Reg { index: SP, .. }, Expr::Const(amount)) =
                        (lhs.as_ref(), rhs.as_ref())
                    else {
                        return false;
                    };
                    // Down by a constant opens the frame, up closes it.
                    let down = (*amount as i64) < 0;
                    match op {
                        BinOp::Sub => moves.push((position, !down)),
                        BinOp::Add => moves.push((position, down)),
                        _ => return false,
                    }
                }
                // A frame pointer names the slots too. The address of a
                // local in that register, as in any other, is not one.
                StmtKind::Assign {
                    dest,
                    value: Expr::Reg { index: SP, .. },
                    ..
                } if dest.index == FP => return false,
                _ => {}
            }
        }
        // The frame is closed where the function returns: in the block
        // that does, or as the last thing before one that only returns,
        // which a way out that opens no frame shares.
        let returns = matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ) || (matches!(moves.last(), Some((last, false)) if last + 1 == block.stmts.len())
            && blocks.get(index + 1).is_some_and(|next| {
                matches!(
                    next.stmts.as_slice(),
                    [Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    }]
                )
            }));
        body.push(match moves.as_slice() {
            [] => 0..block.stmts.len(),
            [(opened, true)] if opening.is_none() => {
                opening = Some(index);
                opened + 1..block.stmts.len()
            }
            [(closed, false)] if returns => 0..*closed,
            _ => return false,
        });
    }
    let Some(opening) = opening else {
        return false;
    };
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    // Where a jump through a register may go besides where it is known
    // to: the cases of the tables read so far, and every block no path
    // shown reaches, which is a case of a table not read yet.
    let mut entered = vec![false; blocks.len()];
    for next in successors.iter().flatten() {
        entered[*next] = true;
    }
    let landings: Vec<usize> = (1..blocks.len())
        .filter(|index| !entered[*index] || cases.contains(&blocks[*index].start))
        .collect();
    let blocks_start: Vec<u64> = blocks.iter().map(|block| block.start).collect();
    let jumps: Vec<usize> = (0..blocks.len())
        .filter(|index| {
            matches!(
                blocks[*index].stmts.last(),
                Some(Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                })
            )
        })
        .collect();
    // The graph with the other jumps through a register going to any
    // landing; where the jump ending `lower` goes is past it.
    let extended = |lower: usize| {
        let mut all = successors.clone();
        for jump in jumps.iter().filter(|jump| **jump != lower) {
            match tables
                .iter()
                .find(|(start, _)| *start == blocks_start[*jump])
            {
                Some((_, targets)) => all[*jump].extend(
                    blocks_start
                        .iter()
                        .enumerate()
                        .filter(|(_, start)| targets.contains(start))
                        .map(|(index, _)| index),
                ),
                None => all[*jump].extend(&landings),
            }
        }
        vlk_ir::ir::cfg::Dominators::new(&all, &vlk_ir::ir::cfg::predecessors(&all))
    };
    // Whether the block `upper` comes before the jump through a register
    // that ends `lower` on every way there.
    let graphs = std::cell::RefCell::new(rustc_hash::FxHashMap::default());
    let before_jump = |upper: usize, lower: usize| {
        upper != lower
            && graphs
                .borrow_mut()
                .entry(lower)
                .or_insert_with(|| extended(lower))
                .dominates(upper, lower)
    };
    let dominators =
        vlk_ir::ir::cfg::Dominators::new(&successors, &vlk_ir::ir::cfg::predecessors(&successors));
    // The blocks that have the frame: those every path to which opens
    // it, and those no path shown reaches, which are the cases of the
    // tables not yet read, entered from blocks that have it.
    let framed =
        |index: usize| dominators.dominates(opening, index) || !dominators.reachable(index);
    let read_only = |address: u64| {
        image
            .section_at(address)
            .is_some_and(|section| section.read_only && !section.executable)
    };
    type Known = rustc_hash::FxHashMap<u16, u64>;
    fn constant(expr: &Expr, known: &Known) -> Option<u64> {
        match expr {
            Expr::Const(value) => Some(*value),
            Expr::Reg { index, .. } => known.get(index).copied(),
            Expr::Bin { op, lhs, rhs } => {
                let (Some(a), Some(b)) = (constant(lhs, known), constant(rhs, known)) else {
                    return None;
                };
                match op {
                    BinOp::Add => Some(a.wrapping_add(b)),
                    BinOp::Sub => Some(a.wrapping_sub(b)),
                    BinOp::And => Some(a & b),
                    BinOp::Or => Some(a | b),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn step(stmt: &Stmt, known: &mut Known) {
        let set = match &stmt.kind {
            StmtKind::Assign {
                dest, value: set, ..
            } => constant(set, known).map(|value| (dest.index, value)),
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            known.remove(&register);
        });
        known.extend(set);
    }
    // An address is often set in two instructions with a block's start between
    // them: a block begins with what every block before it leaves alike.
    let left: Vec<Known> = blocks
        .iter()
        .map(|block| {
            let mut known = Known::default();
            for stmt in &block.stmts {
                step(stmt, &mut known);
            }
            known
        })
        .collect();
    let entering = vlk_ir::ir::cfg::predecessors(&successors);
    let mut written: Vec<(u64, u8)> = Vec::new();
    let mut constants: Vec<(usize, usize, u64, u64)> = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        let mut known = match entering[index].split_first() {
            Some((first, rest)) if index != 0 => left[*first]
                .iter()
                .filter(|(register, value)| {
                    rest.iter()
                        .all(|other| left[*other].get(register) == Some(value))
                })
                .map(|(register, value)| (*register, *value))
                .collect(),
            _ => Known::default(),
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
                && let Some(offset) = slot(addr)
            {
                // A store where the frame is not known to be open may be
                // to any slot.
                if !body[index].contains(&position) || !framed(index) {
                    return false;
                }
                written.push((offset, *width));
                if *width == 4
                    && let Some(value) = constant(value, &known).filter(|value| read_only(*value))
                {
                    constants.push((index, position, offset, value));
                }
            }
            step(stmt, &mut known);
        }
    }
    constants.retain(|(_, _, offset, _)| {
        written
            .iter()
            .filter(|(other, width)| *other < offset + 4 && other + u64::from(*width) > *offset)
            .count()
            == 1
    });
    if constants.is_empty() {
        return false;
    }
    fn fold(expr: &mut Expr, read: &dyn Fn(&Expr) -> Option<u64>) -> bool {
        if let Expr::Load { addr, width: 4, .. } = expr
            && let Some(value) = read(addr)
        {
            *expr = Expr::Const(value);
            return true;
        }
        let mut folded = false;
        for child in vlk_ir::ir::visit::children_mut(expr) {
            folded |= fold(child, read);
        }
        folded
    }
    let mut folded = false;
    for (index, block) in blocks.iter_mut().enumerate() {
        if !matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        ) {
            continue;
        }
        for (position, stmt) in block.stmts.iter_mut().enumerate() {
            if !body[index].contains(&position) {
                continue;
            }
            let read = |addr: &Expr| {
                let Some(offset) = slot(addr) else {
                    return None;
                };
                constants
                    .iter()
                    .find(|(stored, at, slot, _)| {
                        *slot == offset
                            && if *stored == index {
                                *at < position
                            } else {
                                before_jump(*stored, index)
                            }
                    })
                    .map(|(_, _, _, value)| *value)
            };
            for operand in stmt.operands_mut() {
                folded |= fold(operand, &read);
            }
        }
    }
    folded
}

/// Reads of the global offset table's fixed entries, once the passes have
/// worked out their addresses, as the addresses the entries hold.
pub(crate) fn fold_fixed_entries(
    ir: &mut vlk_ir::ir::FunctionIr,
    image: &vlk_loader::loader::Image,
) {
    fn fold(expr: &mut Expr, image: &vlk_loader::loader::Image) {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            fold(child, image);
        }
        if let Expr::Load { addr, width, .. } = expr
            && *width == vlk_arch::arch::pointer_bytes(image.isa)
            && let Expr::Const(address) = addr.as_ref()
            && let Some(value) = image.fixed_table_entry(*address)
        {
            *expr = Expr::Const(value);
        }
    }
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            fold(operand, image);
        }
    }
}

/// Drops the stores that keep the global pointer in the frame, where nothing
/// else names the slot. Unoptimized code reads its table through that copy, and
/// calls restore the register from it: once those reads are folded, the copy is
/// no variable of the function, even where the address of one escapes.
pub(crate) fn drop_global_pointer_saves(
    ir: &mut vlk_ir::ir::FunctionIr,
    image: &vlk_loader::loader::Image,
) {
    use crate::passes::frame_slots::frame_slot;
    let Some(global_pointer) = image.global_pointer else {
        return;
    };
    let word = vlk_arch::arch::pointer_bytes(ir.isa);
    let saved = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store {
            addr,
            value: Expr::Const(value),
            width,
            ..
        } if *value == global_pointer && *width == word => frame_slot(addr, 0, SP),
        _ => None,
    };
    fn named(expr: &Expr, width: u8, found: &mut Vec<(i64, u8)>) {
        if let Some(slot) = frame_slot(expr, 0, SP) {
            found.push((slot, width));
            return;
        }
        let width = match expr {
            Expr::Load { width, .. } => *width,
            _ => 1,
        };
        for child in vlk_ir::ir::visit::children(expr) {
            named(child, width, found);
        }
    }
    let mut slots = FxHashSet::default();
    let mut others = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if vlk_ir::ir::visit::statement_writes_register(stmt, SP) {
            return;
        }
        if let Some(slot) = saved(stmt) {
            slots.insert(slot);
        } else if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
        {
            named(addr, *width, &mut others);
            named(value, 1, &mut others);
        } else {
            for operand in stmt.operands() {
                named(operand, 1, &mut others);
            }
        }
    }
    slots.retain(|slot| {
        others.iter().all(|(other, width)| {
            other + i64::from(*width) <= *slot || slot + i64::from(word) <= *other
        })
    });
    if slots.is_empty() {
        return;
    }
    for block in &mut ir.blocks {
        block
            .stmts
            .retain(|stmt| saved(stmt).is_none_or(|slot| !slots.contains(&slot)));
    }
    // No local reaches into them.
    let mut slots: Vec<i64> = slots.into_iter().collect();
    slots.sort_unstable();
    for slot in slots {
        if !ir.saved_slots.contains(&slot) {
            ir.saved_slots.push(slot);
        }
    }
}
