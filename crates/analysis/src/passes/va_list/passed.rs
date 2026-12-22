//! A list the function sets up and hands to a function that takes a
//! `va_list`, without reading an argument itself.

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    Facts, Layout, List, address, drop_unused_addresses, mentions_arguments, normalize_frame,
    references_ranges, save_areas, slot, start,
};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Place {
    Register(u16),
    Slot(i64, u8),
}

/// The constants and frame addresses that registers and frame slots hold.
type Held = FxHashMap<Place, Expr>;

/// Whether `place` holds bytes of the frame from `from` up to `end`.
fn overlaps(place: Place, from: i64, end: i64) -> bool {
    matches!(place, Place::Slot(start, width) if start < end && start + i64::from(width) > from)
}

fn read(held: &Held, offset: i64, width: u8, big_endian: bool) -> Option<Expr> {
    if let Some(value) = held.get(&Place::Slot(offset, width)) {
        return Some(value.clone());
    }
    let shift = |byte: i64, size: u8| {
        8 * if big_endian {
            i64::from(size) - 1 - byte
        } else {
            byte
        }
    };
    let mut bits = 0;
    for byte in (0..width).map(i64::from) {
        let at = offset + byte;
        let (Place::Slot(start, size), Expr::Const(value)) = held
            .iter()
            .find(|(place, _)| overlaps(**place, at, at + 1))?
        else {
            return None;
        };
        bits |= (value >> shift(at - start, *size) & 0xff) << shift(byte, width);
    }
    Some(Expr::Const(bits))
}

fn value(held: &Held, expr: &Expr, sp: u16, big_endian: bool) -> Option<Expr> {
    if let Some(offset) = slot(expr, sp) {
        return Some(address(sp, offset));
    }
    match expr {
        Expr::Const(_) => Some(expr.clone()),
        Expr::Reg { index, width } => match held.get(&Place::Register(*index))? {
            Expr::Const(value) => Some(Expr::Const(value & mask(u32::from(*width)))),
            address => (*width == 64).then(|| address.clone()),
        },
        Expr::Load {
            addr,
            width,
            signed: false,
        } => {
            let at = value(held, addr, sp, big_endian)?;
            read(held, slot(&at, sp)?, *width, big_endian)
        }
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let base = value(held, lhs, sp, big_endian)?;
            let Expr::Const(by) = value(held, rhs, sp, big_endian)? else {
                return None;
            };
            Some(address(sp, slot(&base, sp)?.checked_add(by as i64)?))
        }
        _ => None,
    }
}

/// Forgets every slot outside the `protected` ranges.
fn forget(held: &mut Held, protected: &[(i64, i64)]) {
    held.retain(|place, _| match place {
        Place::Register(_) => true,
        Place::Slot(start, width) => protected
            .iter()
            .any(|(from, end)| start >= from && start + i64::from(*width) <= *end),
    });
}

/// What the function's calls hand on, and the lists they come from.
struct Passed {
    calls: Vec<(usize, usize)>,
    /// Where each list starts, the one the first call takes first.
    lists: Vec<i64>,
}

struct Search<'a> {
    ir: &'a FunctionIr,
    facts: &'a Facts<'a>,
    layout: Layout,
    incoming: i64,
    /// The fields `va_start` leaves, from where the list starts.
    fields: Vec<(i64, u8, Expr)>,
    sp: u16,
}

impl Search<'_> {
    fn by_reference(&self) -> bool {
        self.layout.has_register_area()
    }

    fn sets(&self, held: &Held, base: i64) -> bool {
        self.fields.iter().all(|(offset, width, value)| {
            read(held, base + offset, *width, self.ir.big_endian).as_ref() == Some(value)
        })
    }

    /// Applies `stmt`. A callee, and a store through an address that is not
    /// known, may write every slot but the `protected` ranges.
    fn step(&self, held: &mut Held, stmt: &Stmt, protected: Option<&[(i64, i64)]>) {
        let known = |held: &Held, expr: &Expr| value(held, expr, self.sp, self.ir.big_endian);
        match stmt {
            Stmt::Assign {
                dest, value: new, ..
            } => {
                let new = known(held, new).and_then(|new| match new {
                    Expr::Const(new) => Some(Expr::Const(new & mask(u32::from(dest.width)))),
                    new => (dest.width == 64).then_some(new),
                });
                match new {
                    Some(new) => held.insert(Place::Register(dest.index), new),
                    None => held.remove(&Place::Register(dest.index)),
                };
            }
            Stmt::Store {
                addr,
                value: new,
                width,
                ..
            } => {
                let new = known(held, new);
                let Some(at) = known(held, addr).and_then(|at| slot(&at, self.sp)) else {
                    if let Some(protected) = protected {
                        forget(held, protected);
                    }
                    return;
                };
                held.retain(|place, _| !overlaps(*place, at, at + i64::from(*width)));
                if let Some(new) = new {
                    let new = match new {
                        Expr::Const(new) => Expr::Const(new & mask(u32::from(*width) * 8)),
                        new => new,
                    };
                    held.insert(Place::Slot(at, *width), new);
                }
            }
            Stmt::Call { .. } | Stmt::Machine { .. } => {
                if let Some(protected) = protected {
                    forget(held, protected);
                }
                // The callee takes arguments from a list it gets the
                // address of.
                if self.by_reference()
                    && let Some(at) = self.argument(held, stmt)
                {
                    let end = at + self.layout.descriptor().size;
                    held.retain(|place, _| !overlaps(*place, at, end));
                }
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    held.remove(&Place::Register(register));
                });
            }
            _ => {}
        }
    }

    /// The frame address `stmt` passes as a `va_list`.
    fn argument(&self, held: &Held, stmt: &Stmt) -> Option<i64> {
        let position = (self.facts.takes_list)(stmt)?;
        let Stmt::Call {
            args: Some(args), ..
        } = stmt
        else {
            return None;
        };
        let taken = value(held, args.get(position)?, self.sp, self.ir.big_endian)?;
        slot(&taken, self.sp)
    }

    /// The calls that take a list as `va_start` leaves it, when every call
    /// that takes one does.
    fn passed(&self, protected: Option<&[(i64, i64)]>) -> Option<Passed> {
        let entry = vlk_ir::ir::cfg::forward_meet(
            &self.ir.blocks,
            &vlk_ir::ir::cfg::all_successors(self.ir),
            [(0, Held::default())],
            |_, _, stmt, held| self.step(held, stmt, protected),
        );
        let mut calls = Vec::new();
        let mut lists = Vec::new();
        for (block, (contents, held)) in self.ir.blocks.iter().zip(entry).enumerate() {
            let Some(mut held) = held else {
                continue;
            };
            for (position, stmt) in contents.stmts.iter().enumerate() {
                if (self.facts.takes_list)(stmt).is_some() {
                    let at = self.argument(&held, stmt)?;
                    let whole = if self.by_reference() {
                        self.sets(&held, at)
                    } else {
                        at == self.incoming
                    };
                    if !whole {
                        return None;
                    }
                    if self.by_reference() {
                        lists.push(at);
                    }
                    let stack = self.layout.descriptor().stack;
                    let mut bases: Vec<i64> = held
                        .keys()
                        .filter_map(|place| match place {
                            Place::Slot(offset, _) => Some(offset - stack),
                            Place::Register(_) => None,
                        })
                        .filter(|base| *base < 0 && self.sets(&held, *base))
                        .collect();
                    bases.sort_unstable();
                    lists.extend(bases);
                    calls.push((block, position));
                }
                self.step(&mut held, stmt, protected);
            }
        }
        let mut seen = FxHashSet::default();
        lists.retain(|base| seen.insert(*base));
        (!calls.is_empty() && !lists.is_empty()).then_some(Passed { calls, lists })
    }

    /// Whether one of `calls` may run after one of them has: the list is
    /// spent by then.
    fn again(&self, calls: &[(usize, usize)]) -> bool {
        let successors = vlk_ir::ir::cfg::all_successors(self.ir);
        calls.iter().any(|(block, position)| {
            let mut reached = FxHashSet::default();
            let mut pending = successors[*block].clone();
            while let Some(next) = pending.pop() {
                if reached.insert(next) {
                    pending.extend(successors[next].iter().copied());
                }
            }
            calls
                .iter()
                .any(|(other, at)| reached.contains(other) || other == block && at > position)
        })
    }
}

/// `value` with each register set once to a frame address read as that
/// address.
fn with_frame_addresses(ir: &FunctionIr, sp: u16) -> FunctionIr {
    let mut ir = ir.clone();
    let mut set: BTreeMap<u16, Option<Expr>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let frame = match stmt {
            Stmt::Assign { dest, value, .. } if dest.width == 64 && slot(value, sp).is_some() => {
                Some(value.clone())
            }
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            set.entry(register)
                .and_modify(|value| *value = None)
                .or_insert_with(|| frame.clone());
        });
    }
    let live = vlk_ir::ir::cfg::live_in(&ir);
    let known: Vec<(u16, Expr)> = set
        .into_iter()
        .filter(|(register, _)| !live[0].contains(register))
        .filter_map(|(register, value)| Some((register, value?)))
        .collect();
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        vlk_ir::ir::visit::replace_reads(stmt, &known);
        for expr in stmt.operands_mut() {
            normalize_frame(expr, sp);
        }
    }
    ir
}

/// Hands `varargs` to each call that takes the list, with the `va_start`
/// that sets it up, when nothing else in the function sees the list, the
/// saved registers or the arguments on the stack. They are objects of their
/// own, which a callee cannot reach from the address of another local.
pub(super) fn recover(ir: &FunctionIr, layout: Layout, facts: &Facts<'_>) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| (facts.takes_list)(stmt).is_some())
        || ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(
                stmt,
                Stmt::Unsupported { .. } | Stmt::Call { args: None, .. }
            ) || vlk_ir::ir::visit::statement_writes_register(stmt, sp)
        })
    {
        return None;
    }
    let mut found = with_frame_addresses(ir, sp);
    found.variadic = true;
    let saves = crate::analysis::variadic::register_saves(&found);
    if saves.is_none() && !matches!(layout, Layout::Stack { .. }) {
        return None;
    }
    let mut list = List {
        floating: false,
        pair: false,
        layout,
        base: 0,
        sp,
        named: ir.params.len() as i64,
    };
    let areas = save_areas(&found, saves.as_ref(), &list)?;
    let incoming = layout.incoming(list.named);
    let setup = start(&found, &list, saves.as_ref(), areas.clone())?;
    let expanded = vlk_ir::ir::va_list::expansion(&setup, ir.big_endian)?;
    let fields = expanded[expanded.len() - layout.descriptor().fields.len()..]
        .iter()
        .map(|stmt| {
            let Stmt::Store {
                addr, value, width, ..
            } = stmt
            else {
                return None;
            };
            let value = match value {
                Expr::Const(value) => Expr::Const(value & mask(u32::from(*width) * 8)),
                value => address(sp, slot(value, sp)?),
            };
            Some((slot(addr, sp)?, *width, value))
        })
        .collect::<Option<Vec<_>>>()?;
    let search = Search {
        ir: &found,
        facts,
        layout,
        incoming,
        fields,
        sp,
    };
    // First as if callees wrote nothing, which finds the lists; what the
    // calls take must then follow from the lists and the saves alone.
    let passed = search.passed(None)?;
    let size = layout.descriptor().size;
    let mut own: Vec<(i64, u8)> = Vec::new();
    for base in &passed.lists {
        own.push((*base, u8::try_from(size).ok()?));
    }
    let mut stores = Vec::new();
    if let Some(saves) = &saves {
        for (block, position) in &saves.stores {
            let Stmt::Store { addr, width, .. } = &found.blocks[*block].stmts[*position] else {
                return None;
            };
            stores.push((slot(addr, sp)?, *width));
        }
    }
    let protected: Vec<(i64, i64)> = own
        .iter()
        .chain(&stores)
        .map(|(start, width)| (*start, start + i64::from(*width)))
        .collect();
    let checked = search.passed(Some(&protected))?;
    if checked.calls != passed.calls || checked.lists != passed.lists || search.again(&passed.calls)
    {
        return None;
    }
    list.base = passed.lists[0];
    let setup = start(&found, &list, saves.as_ref(), areas)?;
    place(&mut found, saves.as_ref(), setup)?;
    let taken = if layout.has_register_area() {
        address(sp, list.base)
    } else {
        Expr::Load {
            addr: Box::new(address(sp, list.base)),
            width: layout.descriptor().pointer,
            signed: false,
        }
    };
    for stmt in found.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Some(position) = (facts.takes_list)(stmt)
            && let Stmt::Call {
                args: Some(args), ..
            } = stmt
        {
            args[position] = Expr::apply(Operation::VaList, vec![taken.clone()]);
        }
    }
    for block in &mut found.blocks {
        block.stmts.retain(|stmt| {
            !matches!(stmt, Stmt::Store { addr, width, .. }
                if slot(addr, sp).is_some_and(|at| own.iter().any(|(base, size)|
                    at >= *base && at + i64::from(*width) <= base + i64::from(*size))))
        });
    }
    crate::passes::dce::dce_flow(&mut found);
    own.extend(stores);
    drop_unused_addresses(&mut found, sp, &own);
    let seen = found
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| !vlk_ir::ir::va_list::is_list_access(stmt))
        .flat_map(Stmt::operands)
        .filter(|expr| !vlk_ir::ir::va_list::is_list(expr))
        .any(|expr| references_ranges(expr, sp, &own) || mentions_arguments(expr, incoming, sp));
    (!seen).then_some(found)
}

/// Puts `setup` where the last register is saved, in place of the saves, or
/// at the start where none are. Nothing on the way there may change what it
/// saves.
fn place(
    ir: &mut FunctionIr,
    saves: Option<&crate::analysis::variadic::RegisterSaves>,
    setup: Stmt,
) -> Option<()> {
    let Some(saves) = saves else {
        ir.blocks[0].stmts.insert(0, setup);
        return Some(());
    };
    let mut stores = saves.stores.clone();
    stores.sort_unstable();
    let last = *stores.last()?;
    let mut read = FxHashSet::default();
    for operand in setup.operands() {
        vlk_ir::ir::visit::collect_reads(operand, &mut read);
    }
    let changed = ir.blocks[..=last.0]
        .iter()
        .enumerate()
        .flat_map(|(block, contents)| {
            contents
                .stmts
                .iter()
                .enumerate()
                .map(move |(position, stmt)| ((block, position), stmt))
        })
        .take_while(|(at, _)| *at < last)
        .any(|(_, stmt)| {
            read.iter()
                .any(|register| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
        });
    if changed {
        return None;
    }
    let at = ir.blocks[last.0].stmts[last.1].origin();
    ir.blocks[last.0].stmts[last.1] = setup.with_origin(at);
    for (block, position) in stores[..stores.len() - 1].iter().rev() {
        ir.blocks[*block].stmts.remove(*position);
    }
    if saves.guard {
        ir.blocks[0].stmts.pop();
    }
    Some(())
}

#[cfg(test)]
mod tests;
