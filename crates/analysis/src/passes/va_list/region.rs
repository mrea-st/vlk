//! Recovers several arguments a loop reads each turn, where its compiler let
//! the ways of one read run into those of the next: no single read then
//! starts and ends in one place. The region from the loop's header to past
//! the last read is found first, by running it from every state the list may
//! be in, and then replaced as a whole.

use rustc_hash::FxHashSet;

use vlk_ir::ir::va_list::Arg;
use vlk_ir::ir::{Expr, FunctionIr, MachineInstruction, RegRef, Stmt};

use super::{
    ARGUMENT, Known, List, STACK, State, TOP, UNKNOWN, address, fresh_register, list_reached,
    only_low_bits, slot, step_held, take_argument,
};

/// The top of the floating-point save area, where the list keeps its own.
const FLOAT_TOP: u16 = u16::MAX - 4;
/// The arguments a turn reads, from here down.
const ARGUMENTS: u16 = u16::MAX - 5;
const MOST_READS: usize = 3;

struct Region {
    start: usize,
    /// The first statement past it.
    end: (usize, usize),
    /// Whether each argument is a float, its width, and whether it is read signed.
    reads: Vec<(bool, u8, bool)>,
    /// The stores to the frame outside the list, in order.
    stores: Vec<Stmt>,
    /// What each register read past the region holds there.
    values: Vec<(u16, Expr)>,
    /// The registers that hold fields of the list as each turn starts.
    held: Vec<u16>,
}

/// Where one state's run stands before a statement, past every read.
struct Point {
    at: (usize, usize),
    state: State,
    stores: Vec<Stmt>,
}

/// The list before and after the reads, for one pair of register counts.
struct Turn<'a> {
    reads: Vec<(&'a List, Expr)>,
    before: State,
    after: Vec<((i64, u8), Expr)>,
}

pub(super) fn recover(
    ir: &mut FunctionIr,
    classes: &[List],
    first_block: usize,
    fresh: &mut FxHashSet<u16>,
) -> bool {
    let mut orders: Vec<Vec<usize>> = vec![Vec::new()];
    let mut longer = Vec::new();
    for _ in 0..MOST_READS {
        orders = orders
            .iter()
            .flat_map(|order| {
                (0..classes.len()).map(|class| order.iter().copied().chain([class]).collect())
            })
            .collect();
        longer.extend(orders.iter().filter(|order| order.len() > 1).cloned());
    }
    (first_block..ir.blocks.len()).any(|start| {
        let Some(held) = held_at(ir, &classes[0], start) else {
            return false;
        };
        longer.iter().any(|order| {
            let order: Vec<&List> = order.iter().map(|class| &classes[*class]).collect();
            find(ir, &order, start, &held).is_some_and(|region| replace(ir, &region, &order, fresh))
        })
    })
}

/// The registers that hold a field of the list where control first enters
/// the loop at `start`, and are read from there; none where it is no loop.
fn held_at(ir: &FunctionIr, list: &List, start: usize) -> Option<Vec<(u16, (i64, u8))>> {
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let mut within = FxHashSet::default();
    let mut pending = vec![start];
    while let Some(block) = pending.pop() {
        for next in &cfg.successors[block] {
            if within.insert(*next) {
                pending.push(*next);
            }
        }
    }
    if !within.contains(&start) {
        return None;
    }
    let reached = list_reached(ir, list);
    let entry = vlk_ir::ir::cfg::forward_meet(
        &ir.blocks,
        &cfg.successors,
        [(0, Known::default())],
        |_, _, stmt, known| step_held(stmt, list, reached, known),
    );
    let live = &vlk_ir::ir::cfg::live_in(ir)[start];
    let mut held: Option<Vec<(u16, (i64, u8))>> = None;
    for &before in cfg.predecessors[start]
        .iter()
        .filter(|before| !within.contains(before))
    {
        let mut known = entry[before].clone()?;
        for stmt in &ir.blocks[before].stmts {
            step_held(stmt, list, reached, &mut known);
        }
        let holds = |(register, field): &(u16, (i64, u8))| {
            known
                .get(&(*register, true))
                .is_some_and(|held| held.past == 0 && held.field == *field)
        };
        held = Some(match held {
            Some(held) => held.into_iter().filter(holds).collect(),
            None => known
                .iter()
                .filter(|((register, exact), held)| {
                    *exact && held.past == 0 && live.contains(register)
                })
                .map(|((register, _), held)| (*register, held.field))
                .collect(),
        });
    }
    held
}

/// The turn that reads `order` with `counts` registers of each class taken.
fn turn<'a>(ir: &FunctionIr, order: &[&'a List], mut counts: [Option<i64>; 2]) -> Option<Turn<'a>> {
    let list = order[0];
    let descriptor = list.layout.descriptor();
    let mut before = State::new(ir);
    let own_top = descriptor.tops[0] != descriptor.tops[1];
    let mut after = Vec::new();
    for (top, register) in descriptor.tops.into_iter().zip([TOP, FLOAT_TOP]) {
        if register == TOP || own_top {
            let field = (list.base + top, descriptor.pointer);
            before.memory.insert(field, Expr::reg(register, 64));
            after.push((field, Expr::reg(register, 64)));
        }
    }
    let pointer = (list.stack(), descriptor.pointer);
    let mut stack = Expr::reg(STACK, 64);
    before.memory.insert(pointer, stack.clone());
    for (count, offset) in counts.iter().zip(descriptor.offsets) {
        let field = (list.base + offset?, descriptor.counter);
        if let Some(count) = count {
            before.memory.insert(field, list.counter(*count));
        }
    }
    let mut reads = Vec::new();
    for class in order {
        let count = counts[usize::from(class.floating)].as_mut()?;
        let at = if class.in_registers(*count) {
            let mut at = class.saved(*count);
            if class.floating && own_top {
                super::replace_expr(&mut at, &Expr::reg(TOP, 64), &Expr::reg(FLOAT_TOP, 64));
            }
            at
        } else {
            let (at, next) = class.overflow_from(stack);
            stack = next;
            at
        };
        *count = class.after(*count);
        reads.push((*class, at));
    }
    after.push((pointer, stack));
    for (count, offset) in counts.iter().zip(descriptor.offsets) {
        let field = (list.base + offset?, descriptor.counter);
        let value = match count {
            Some(count) => list.counter(*count),
            None => field_value(&before, field, list.sp),
        };
        after.push((field, value));
    }
    Some(Turn {
        reads,
        before,
        after,
    })
}

fn field_value(state: &State, (offset, width): (i64, u8), sp: u16) -> Expr {
    state.read(offset, width).unwrap_or(Expr::Load {
        addr: Box::new(address(sp, offset)),
        width,
        signed: false,
    })
}

/// The region that reads `order` from `start`, when it ends in one place
/// where every state the list may be in leaves the same values.
fn find(
    ir: &FunctionIr,
    order: &[&List],
    start: usize,
    held: &[(u16, (i64, u8))],
) -> Option<Region> {
    let states = |floating: bool| -> Vec<Option<i64>> {
        order
            .iter()
            .find(|class| class.floating == floating)
            .map_or(vec![None], |class| {
                class.states().into_iter().map(Some).collect()
            })
    };
    let mut runs: Vec<(Turn<'_>, Vec<Point>)> = Vec::new();
    for general in states(false) {
        for floating in states(true) {
            let turn = turn(ir, order, [general, floating])?;
            let points = run(ir, &turn, start, held);
            if points.is_empty() {
                return None;
            }
            runs.push((turn, points));
        }
    }
    let ends: Vec<(usize, usize)> = runs[0].1.iter().rev().map(|point| point.at).collect();
    let live_out = vlk_ir::ir::cfg::live_out(ir);
    ends.into_iter().find_map(|end| {
        let ends: Vec<(&Turn<'_>, &Point)> = runs
            .iter()
            .map(|(turn, points)| Some((turn, points.iter().find(|point| point.at == end)?)))
            .collect::<Option<_>>()?;
        let mut live = live_out[end.0].clone();
        for stmt in ir.blocks[end.0].stmts[end.1..].iter().rev() {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            live.retain(|register| !writes.contains(register));
            live.extend(reads);
        }
        agreed(ir, &ends, start, held, &live)
    })
}

/// Runs the blocks from `start` on with the list as `turn` finds it, and
/// gives each place past the reads up to the first statement whose effect
/// is not known.
fn run(ir: &FunctionIr, turn: &Turn<'_>, start: usize, held: &[(u16, (i64, u8))]) -> Vec<Point> {
    let list = turn.reads[0].0;
    let mut state = turn.before.clone();
    for (register, field) in held {
        let value = field_value(&state, *field, list.sp);
        state.regs.insert(*register, value);
    }
    let mut left: Vec<usize> = (0..turn.reads.len()).collect();
    let mut stores = Vec::new();
    let mut points = Vec::new();
    let mut seen = FxHashSet::default();
    let mut block = start;
    while seen.insert(block) {
        let mut next = block + 1;
        let Some(contents) = ir.blocks.get(block) else {
            return points;
        };
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if left.is_empty() {
                points.push(Point {
                    at: (block, position),
                    state: state.clone(),
                    stores: stores.clone(),
                });
            }
            let Some(known) = evaluate(&mut state, stmt, turn, &mut left) else {
                return points;
            };
            match known {
                Stmt::Assign { dest, value, .. } if matches!(dest.width, 32 | 64) => {
                    let value = if dest.width == 32 {
                        list.low_word(value)
                    } else {
                        value
                    };
                    state.regs.insert(dest.index, value);
                }
                Stmt::Store {
                    ref addr,
                    ref value,
                    width,
                    ..
                } => {
                    let Some(offset) = slot(addr, list.sp) else {
                        return points;
                    };
                    let value = match value {
                        Expr::Const(value) => {
                            Expr::Const(value & vlk_ir::ir::semantics::mask(u32::from(width) * 8))
                        }
                        value => value.clone(),
                    };
                    let fields = list.fields();
                    let apart = fields.iter().all(|(field, size)| {
                        offset + i64::from(width) <= *field || offset >= field + i64::from(*size)
                    });
                    if !apart && !fields.contains(&(offset, width))
                        || state.store(offset, width, value).is_none()
                    {
                        return points;
                    }
                    if apart {
                        stores.push(known);
                    }
                }
                Stmt::Br {
                    target: Some(target),
                    ..
                } => {
                    let Some(at) = ir.blocks.iter().position(|block| block.start == target) else {
                        return points;
                    };
                    next = at;
                }
                Stmt::Brif {
                    cond,
                    lhs: Expr::Const(left),
                    rhs: Expr::Const(right),
                    target,
                    ..
                } => {
                    let Stmt::Brif { lhs, rhs, .. } = stmt else {
                        return points;
                    };
                    let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
                    if vlk_ir::ir::semantics::holds(cond, left, right, bits) {
                        let Some(at) = ir.blocks.iter().position(|block| block.start == target)
                        else {
                            return points;
                        };
                        next = at;
                    }
                }
                _ => return points,
            }
        }
        block = next;
    }
    points
}

/// `stmt` with its operands as `state` knows them, taking the argument it
/// reads, if any, off `left`.
fn evaluate(
    state: &mut State,
    stmt: &Stmt,
    turn: &Turn<'_>,
    left: &mut Vec<usize>,
) -> Option<Stmt> {
    let operands = |state: &mut State, list: &List, expected: Option<&Expr>| {
        let mut known = stmt.clone();
        for operand in known.operands_mut() {
            *operand = state.eval(operand, list, expected)?;
        }
        Some(known)
    };
    if let Some(known) = operands(state, turn.reads[0].0, None) {
        return Some(known);
    }
    let (place, mut known) = left.iter().enumerate().find_map(|(place, read)| {
        let (list, at) = &turn.reads[*read];
        state.argument = None;
        let known = operands(state, list, Some(at));
        known
            .filter(|_| state.argument.is_some())
            .map(|known| (place, known))
    })?;
    state.argument = None;
    let read = left.remove(place);
    for operand in known.operands_mut() {
        super::replace_expr(operand, &Expr::reg(ARGUMENT, 64), &argument(read));
    }
    Some(known)
}

fn argument(read: usize) -> Expr {
    Expr::reg(ARGUMENTS - read as u16, 64)
}

/// The region from `start` to `ends`, when the list is there as the reads
/// leave it and every state leaves the same stores and live registers.
fn agreed(
    ir: &FunctionIr,
    ends: &[(&Turn<'_>, &Point)],
    start: usize,
    held: &[(u16, (i64, u8))],
    live: &FxHashSet<u16>,
) -> Option<Region> {
    let (turn, first) = ends.first()?;
    let list = turn.reads[0].0;
    let end = first.at;
    let mut values: Vec<(u16, Expr)> = Vec::new();
    for register in first
        .state
        .regs
        .keys()
        .filter(|register| live.contains(register))
    {
        if let Some((_, field)) = held.iter().find(|(held, _)| held == register) {
            if ends.iter().any(|(_, point)| {
                point.state.regs.get(register) != Some(&field_value(&point.state, *field, list.sp))
            }) {
                return None;
            }
        } else {
            values.push((*register, first.state.regs[register].clone()));
        }
    }
    for (turn, point) in ends {
        if turn
            .after
            .iter()
            .any(|(field, value)| field_value(&point.state, *field, list.sp) != *value)
            || values
                .iter()
                .any(|(register, value)| point.state.regs.get(register) != Some(value))
            || point
                .state
                .regs
                .keys()
                .any(|register| live.contains(register) && !first.state.regs.contains_key(register))
            || point.stores.len() != first.stores.len()
            || point
                .stores
                .iter()
                .zip(&first.stores)
                .any(|(one, other)| !one.operands().into_iter().eq(other.operands()))
        {
            return None;
        }
    }
    // Each turn starts with the registers as the last one left them.
    let rest = &ir.blocks[end.0].stmts[end.1..];
    let predecessors = vlk_ir::ir::cfg::Cfg::of(ir).predecessors;
    let changed = rest.iter().any(|stmt| {
        matches!(stmt, Stmt::Store { .. })
            || held
                .iter()
                .any(|(register, _)| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
    });
    let returns = predecessors[start].contains(&end.0);
    if !held.is_empty() && (changed || !returns || back_edges(ir, start) != 1) {
        return None;
    }
    let exprs = || {
        values
            .iter()
            .map(|(_, value)| value)
            .chain(first.stores.iter().flat_map(Stmt::operands))
    };
    let placeholders = [TOP, FLOAT_TOP, STACK, UNKNOWN];
    let mut loads_frame = false;
    for expr in exprs() {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(expr, &mut reads);
        if placeholders.iter().any(|register| reads.contains(register)) {
            return None;
        }
        loads_frame |= reads_frame(expr, list.sp);
    }
    if loads_frame && !first.stores.is_empty() {
        return None;
    }
    let reads = (0..turn.reads.len())
        .map(|read| {
            let mut found = exprs().filter_map(|expr| argument_load(expr, &argument(read)));
            let (width, signed) = found.next()?;
            found.all(|other| other == (width, signed)).then_some((
                turn.reads[read].0.floating,
                width,
                signed,
            ))
        })
        .collect::<Option<_>>()?;
    Some(Region {
        start,
        end,
        reads,
        stores: first.stores.clone(),
        values: in_order(values)?,
        held: held.iter().map(|(register, _)| *register).collect(),
    })
}

/// How many blocks of the loop at `start` lead back to it.
fn back_edges(ir: &FunctionIr, start: usize) -> usize {
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let mut within = FxHashSet::default();
    let mut pending = vec![start];
    while let Some(block) = pending.pop() {
        for next in &cfg.successors[block] {
            if within.insert(*next) {
                pending.push(*next);
            }
        }
    }
    cfg.predecessors[start]
        .iter()
        .filter(|before| within.contains(before))
        .count()
}

fn reads_frame(expr: &Expr, sp: u16) -> bool {
    matches!(expr, Expr::Load { addr, .. } if slot(addr, sp).is_some())
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|expr| reads_frame(expr, sp))
}

fn argument_load(expr: &Expr, argument: &Expr) -> Option<(u8, bool)> {
    match expr {
        Expr::Load {
            addr,
            width,
            signed,
        } if **addr == *argument => Some((*width, *signed)),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .find_map(|expr| argument_load(expr, argument)),
    }
}

/// `values` so that none is set before another reads what it held.
fn in_order(mut values: Vec<(u16, Expr)>) -> Option<Vec<(u16, Expr)>> {
    let mut ordered = Vec::new();
    while !values.is_empty() {
        let next = values.iter().position(|(register, _)| {
            values.iter().all(|(other, value)| {
                let mut reads = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut reads);
                other == register || !reads.contains(register)
            })
        })?;
        ordered.push(values.remove(next));
    }
    Some(ordered)
}

/// Puts `va_arg` for each read, and what the region leaves, in its place.
/// `ir` stays as it was where something else enters the region or reads a
/// register that held a field of the list.
fn replace(
    ir: &mut FunctionIr,
    region: &Region,
    order: &[&List],
    fresh: &mut FxHashSet<u16>,
) -> bool {
    let list = order[0];
    let (end, from) = region.end;
    let mut stmts = Vec::new();
    let mut set = region.stores.clone();
    set.extend(region.values.iter().map(|(register, value)| Stmt::Assign {
        dest: RegRef {
            index: *register,
            width: 64,
        },
        value: value.clone(),
        at: None,
    }));
    for (read, (float, width, signed)) in region.reads.iter().enumerate() {
        let Some(dest) = fresh_register(fresh) else {
            return false;
        };
        let mut low = *width < 8;
        for stmt in &mut set {
            for operand in stmt.operands_mut() {
                super::replace_expr(operand, &argument(read), &Expr::reg(ARGUMENT, 64));
            }
            let reads = stmt
                .operands()
                .into_iter()
                .any(|expr| argument_load(expr, &Expr::reg(ARGUMENT, 64)).is_some());
            low &= !reads || only_low_bits(stmt, *width);
            for operand in stmt.operands_mut() {
                take_argument(operand, dest);
            }
        }
        stmts.push(Stmt::Machine {
            at: None,
            instruction: MachineInstruction::VaArg(Arg {
                layout: list.layout.ir(),
                float: *float,
                width: *width,
                signed: *signed || low,
            }),
            inputs: vec![address(list.sp, list.base)],
            outputs: vec![RegRef {
                index: dest,
                width: 64,
            }],
        });
    }
    stmts.extend(set);
    let mut replaced = ir.clone();
    let rest = replaced.blocks[end].stmts.split_off(from);
    if end == region.start {
        stmts.extend(rest);
    } else {
        stmts.push(Stmt::Br {
            target: Some(ir.blocks[end].start),
            at: None,
        });
        replaced.blocks[end].stmts = rest;
    }
    replaced.blocks[region.start].stmts = stmts;
    let cfg = vlk_ir::ir::cfg::Cfg::of(&replaced);
    let live = vlk_ir::ir::cfg::reach(&cfg.successors);
    if end != region.start
        && cfg.predecessors[end]
            .iter()
            .any(|before| live[*before] && *before != region.start)
    {
        return false;
    }
    let mut block = 0;
    replaced.blocks.retain(|_| {
        block += 1;
        live[block - 1]
    });
    if replaced
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            region
                .held
                .iter()
                .any(|register| vlk_ir::ir::visit::statement_reads_register(stmt, *register))
        })
    {
        return false;
    }
    *ir = replaced;
    true
}

#[cfg(test)]
mod tests;
