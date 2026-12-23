//! A list the function sets up and hands to a function that takes a
//! `va_list`, without reading an argument itself.

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    Facts, List, ListLayout, Variadic, address, drop_unused_addresses, mentions_arguments,
    normalize_addresses, references_ranges, save_areas, slot, start, unread_without_floats,
};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, MachineInstruction, Operation, Stmt, StmtKind};
use vlk_types::types::Convention;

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

/// How the function addresses its frame.
#[derive(Clone, Copy)]
struct Frame {
    sp: u16,
    big_endian: bool,
    /// The bits of an address.
    address: u8,
}

fn value(held: &Held, expr: &Expr, frame: Frame) -> Option<Expr> {
    if let Some(offset) = slot(expr, frame.sp) {
        return Some(address(frame.sp, offset));
    }
    match expr {
        Expr::Const(_) => Some(expr.clone()),
        Expr::Reg { index, width } => match held.get(&Place::Register(*index))? {
            Expr::Const(value) => Some(Expr::Const(value & mask(u32::from(*width)))),
            address => (*width >= frame.address).then(|| address.clone()),
        },
        Expr::Load {
            addr,
            width,
            signed: false,
        } => {
            let at = value(held, addr, frame)?;
            read(held, slot(&at, frame.sp)?, *width, frame.big_endian)
        }
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let base = value(held, lhs, frame)?;
            let Expr::Const(by) = value(held, rhs, frame)? else {
                return None;
            };
            Some(address(
                frame.sp,
                slot(&base, frame.sp)?.checked_add(by as i64)?,
            ))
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
    /// Which argument of each call is the list.
    arguments: Vec<usize>,
    /// Where each list starts, the one the first call takes first.
    lists: Vec<i64>,
}

struct Search<'a> {
    ir: &'a FunctionIr,
    facts: &'a Facts<'a>,
    layout: Variadic,
    incoming: i64,
    /// The fields `va_start` leaves, from where the list starts.
    fields: Vec<(i64, u8, Expr)>,
    /// Whether a callee that is not known to take a list may get one: an
    /// address says so itself where it is one of all the fields `va_start`
    /// sets, or of the first further argument, and C passes it alike where a
    /// `va_list` is an array or a pointer.
    any_callee: bool,
    sp: u16,
}

impl Search<'_> {
    fn frame(&self) -> Frame {
        Frame {
            sp: self.sp,
            big_endian: self.ir.big_endian,
            address: self.layout.list.descriptor().pointer * 8,
        }
    }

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
        let known = |held: &Held, expr: &Expr| value(held, expr, self.frame());
        match &stmt.kind {
            StmtKind::Assign {
                dest, value: new, ..
            } => {
                let new = known(held, new).and_then(|new| match new {
                    Expr::Const(new) => Some(Expr::Const(new & mask(u32::from(dest.width)))),
                    new => (dest.width >= self.frame().address).then_some(new),
                });
                match new {
                    Some(new) => held.insert(Place::Register(dest.index), new),
                    None => held.remove(&Place::Register(dest.index)),
                };
            }
            StmtKind::Store {
                addr,
                value: new,
                width,
                ..
            } => {
                let Some(at) = known(held, addr).and_then(|at| slot(&at, self.sp)) else {
                    if let Some(protected) = protected {
                        forget(held, protected);
                    }
                    return;
                };
                let end = i64::from(*width);
                // A copy of memory that is known in part, as a list with
                // padding is, leaves the same parts known.
                let copied: Vec<(Place, Expr)> = match new {
                    Expr::Load {
                        addr, width: read, ..
                    } if read == width => known(held, addr)
                        .and_then(|from| slot(&from, self.sp))
                        .into_iter()
                        .flat_map(|from| {
                            held.iter().filter_map(move |(place, value)| match place {
                                Place::Slot(start, size)
                                    if *start >= from && start + i64::from(*size) <= from + end =>
                                {
                                    Some((Place::Slot(at + start - from, *size), value.clone()))
                                }
                                _ => None,
                            })
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                let new = known(held, new);
                held.retain(|place, _| !overlaps(*place, at, at + end));
                if new.is_none() {
                    held.extend(copied);
                }
                if let Some(new) = new {
                    let new = match new {
                        Expr::Const(new) => Expr::Const(new & mask(u32::from(*width) * 8)),
                        new => new,
                    };
                    held.insert(Place::Slot(at, *width), new);
                }
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                if let Some(protected) = protected {
                    forget(held, protected);
                }
                // The callee takes arguments from a list it gets the
                // address of.
                if self.by_reference()
                    && let Some((_, Some(at))) = self.argument(held, stmt)
                {
                    let end = at + self.layout.list.descriptor().size;
                    held.retain(|place, _| !overlaps(*place, at, end));
                }
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    held.remove(&Place::Register(register));
                });
            }
            _ => {}
        }
    }

    /// The argument of `stmt` that is a `va_list`, and the frame address it
    /// passes there.
    fn argument(&self, held: &Held, stmt: &Stmt) -> Option<(usize, Option<i64>)> {
        let StmtKind::Call(Call { args, .. }) = &stmt.kind else {
            return None;
        };
        let args = args.as_deref().unwrap_or_default();
        let given = |arg: &Expr| {
            let taken = value(held, arg, self.frame())?;
            slot(&taken, self.sp)
        };
        if let Some(position) = (self.facts.takes_list)(stmt) {
            return Some((position, args.get(position).and_then(given)));
        }
        if !self.any_callee {
            return None;
        }
        args.iter().enumerate().find_map(|(position, arg)| {
            let at = given(arg).filter(|at| self.whole(held, *at))?;
            Some((position, Some(at)))
        })
    }

    /// Whether `at` is what `va_start` leaves a list as.
    fn whole(&self, held: &Held, at: i64) -> bool {
        if self.by_reference() {
            self.sets(held, at)
        } else {
            at == self.incoming
        }
    }

    /// The calls that take a list as `va_start` leaves it, when every call
    /// that takes one does. A call that takes a list that is a pointer may be
    /// given it without a slot that keeps it.
    fn passed(&self, protected: Option<&[(i64, i64)]>) -> Option<Passed> {
        let entry = vlk_ir::ir::cfg::forward(
            &mut vlk_ir::ir::cfg::analysis(
                |held: &mut Held, _, stmt| self.step(held, stmt, protected),
                vlk_ir::ir::cfg::agree,
            ),
            &self.ir.blocks,
            &vlk_ir::ir::cfg::Cfg::of(self.ir),
            [(0, Held::default())],
        );
        let mut calls = Vec::new();
        let mut arguments = Vec::new();
        let mut lists = Vec::new();
        for (block, (contents, held)) in self.ir.blocks.iter().zip(entry).enumerate() {
            let Some(mut held) = held else {
                continue;
            };
            for (position, stmt) in contents.stmts.iter().enumerate() {
                if let Some((argument, at)) = self.argument(&held, stmt) {
                    let at = at.filter(|at| self.whole(&held, *at))?;
                    if self.by_reference() {
                        lists.push(at);
                    }
                    let stack = self.layout.list.descriptor().stack;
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
                    arguments.push(argument);
                }
                self.step(&mut held, stmt, protected);
            }
        }
        let mut seen = FxHashSet::default();
        lists.retain(|base| seen.insert(*base));
        (!calls.is_empty() && !(self.by_reference() && lists.is_empty())).then_some(Passed {
            calls,
            arguments,
            lists,
        })
    }

    /// Whether each of `calls` may run after one of them has: the list C
    /// hands over is spent by then, and has to start again.
    fn again(&self, calls: &[(usize, usize)]) -> Vec<bool> {
        calls
            .iter()
            .map(|call| {
                calls
                    .iter()
                    .any(|earlier| follows(self.ir, *earlier, *call))
            })
            .collect()
    }
}

/// `value` with each register set once to a frame address read as that
/// address.
pub(crate) fn with_frame_addresses(ir: &FunctionIr, sp: u16) -> FunctionIr {
    let mut ir = ir.clone();
    let address = vlk_arch::arch::pointer_bytes(ir.isa) * 8;
    normalize_addresses(&mut ir, sp);
    for block in &mut ir.blocks {
        super::forward(&mut block.stmts, &[], (sp, address));
    }
    let mut set: BTreeMap<u16, Option<Expr>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let frame = match &stmt.kind {
            StmtKind::Assign { dest, value, .. }
                if dest.width >= address && slot(value, sp).is_some() =>
            {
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
    }
    normalize_addresses(&mut ir, sp);
    ir
}

/// Whether the statement at `(other, at)` may run after the one at
/// `(block, position)` has.
fn follows(
    ir: &FunctionIr,
    (block, position): (usize, usize),
    (other, at): (usize, usize),
) -> bool {
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    let mut reached = FxHashSet::default();
    let mut pending = successors[block].clone();
    while let Some(next) = pending.pop() {
        if reached.insert(next) {
            pending.extend(successors[next].iter().copied());
        }
    }
    reached.contains(&other) || other == block && at > position
}

/// The stores just before the end of `stmts` that copy the whole of `list` to
/// the frame offset `at`, with nothing between them that may change either.
fn copied(stmts: &[Stmt], list: &List, at: i64) -> Option<Vec<usize>> {
    let size = list.layout.list.descriptor().size;
    let mut left: FxHashSet<i64> = (0..size).collect();
    let mut stores = Vec::new();
    for (position, stmt) in stmts.iter().enumerate().rev() {
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let to = slot(addr, list.sp)?;
                let end = to + i64::from(*width);
                if to >= at && end <= at + size {
                    let from = to - at + list.base;
                    let whole = matches!(value, Expr::Load { addr, width: read, .. }
                        if read == width && slot(addr, list.sp) == Some(from));
                    if !whole || !(to - at..end - at).all(|byte| left.remove(&byte)) {
                        return None;
                    }
                    stores.push(position);
                    if left.is_empty() {
                        return Some(stores);
                    }
                } else if to < at + size && end > at || to < list.base + size && end > list.base {
                    return None;
                }
            }
            StmtKind::Assign { .. } => {}
            _ => return None,
        }
    }
    None
}

/// `value` with its constants summed, and without the mask that keeps a
/// 32-bit pointer's own bits.
fn bare(value: &Expr, list: &List) -> Expr {
    match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if list.layout.list.descriptor().pointer == 4 && **rhs == Expr::Const(0xffff_ffff) => {
            bare(lhs, list)
        }
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match super::add(bare(lhs, list), bare(rhs, list)) {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } if *rhs == Expr::Const(0) => *lhs,
            sum => sum,
        },
        value => value.clone(),
    }
}

/// Whether the slot of `list`, a pointer, holds `value` after `stmts`, as
/// the last store to it left it.
fn in_list(stmts: &[Stmt], list: &List, value: &Expr) -> bool {
    let pointer = i64::from(list.layout.list.descriptor().pointer);
    let value = bare(value, list);
    let mut read = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(&value, &mut read);
    if vlk_ir::ir::visit::reads_memory(&value) {
        return false;
    }
    for stmt in stmts.iter().rev() {
        match &stmt.kind {
            StmtKind::Store {
                addr,
                value: stored,
                width,
                ..
            } => {
                let Some(at) = slot(addr, list.sp) else {
                    return false;
                };
                if at == list.base && i64::from(*width) == pointer {
                    return bare(stored, list) == value;
                }
                if at < list.base + pointer && at + i64::from(*width) > list.base {
                    return false;
                }
            }
            StmtKind::Assign { dest, .. } if !read.contains(&dest.index) => {}
            _ => return false,
        }
    }
    false
}

/// Whether C passes the address of a list to a callee whatever that declares.
/// Each ARM ABI but Apple's has a structure for a list.
pub(super) fn any_callee(convention: Convention, layout: Variadic) -> bool {
    !matches!(convention, Convention::Aapcs32) && layout.list != ListLayout::Aapcs64
}

/// Names `list` in each call that takes it as the statements before leave
/// it, and gives the copies of it that the calls took: nothing else may
/// refer to them. None where a call takes another list.
pub(super) fn hand_on(
    ir: &mut FunctionIr,
    list: &List,
    facts: &Facts<'_>,
) -> Option<Vec<(i64, u8)>> {
    let descriptor = list.layout.list.descriptor();
    let any_callee = any_callee(ir.convention, list.layout);
    let whole = Expr::Load {
        addr: Box::new(address(list.sp, list.base)),
        width: descriptor.pointer,
        signed: false,
    };
    let names_list = |stmts: &[Stmt], position: usize| {
        let StmtKind::Call(Call {
            args: Some(args), ..
        }) = &stmts[position].kind
        else {
            return None;
        };
        args.iter().position(|arg| {
            if list.layout.has_register_area() {
                slot(arg, list.sp) == Some(list.base)
            } else {
                bare(arg, list) == whole || in_list(&stmts[..position], list, arg)
            }
        })
    };
    let mut copies = Vec::new();
    for block in &mut ir.blocks {
        let mut position = 0;
        while position < block.stmts.len() {
            let stmt = &block.stmts[position];
            let argument = (facts.takes_list)(stmt).or_else(|| {
                any_callee
                    .then(|| names_list(&block.stmts, position))
                    .flatten()
            });
            if let Some(argument) = argument {
                let StmtKind::Call(Call {
                    args: Some(args), ..
                }) = &block.stmts[position].kind
                else {
                    return None;
                };
                let given = args.get(argument)?;
                let taken = if list.layout.has_register_area() {
                    let at = slot(given, list.sp)?;
                    if at != list.base {
                        for store in copied(&block.stmts[..position], list, at)? {
                            block.stmts.remove(store);
                            position -= 1;
                        }
                        copies.push((at, u8::try_from(descriptor.size).ok()?));
                    }
                    address(list.sp, list.base)
                } else {
                    if bare(given, list) != whole && !in_list(&block.stmts[..position], list, given)
                    {
                        return None;
                    }
                    whole.clone()
                };
                if let StmtKind::Call(Call {
                    args: Some(args), ..
                }) = &mut block.stmts[position].kind
                {
                    args[argument] = Expr::apply(Operation::VaList, vec![taken]);
                }
            }
            position += 1;
        }
    }
    Some(copies)
}

/// Whether the function uses its list after a call that took it: the call
/// leaves it with no defined value.
pub(super) fn used_after_call(ir: &FunctionIr) -> bool {
    let mut calls = Vec::new();
    let mut uses = Vec::new();
    for (block, contents) in ir.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if stmt
                .operands()
                .into_iter()
                .any(vlk_ir::ir::va_list::is_list)
            {
                calls.push((block, position));
                uses.push((block, position));
            } else if vlk_ir::ir::va_list::is_list_access(stmt) {
                uses.push((block, position));
            }
        }
    }
    calls
        .iter()
        .any(|call| uses.iter().any(|later| follows(ir, *call, *later)))
}

/// The `va_start` that sets the list of `setup`, whose save areas are
/// `areas` inputs, up once more.
fn start_again(setup: &Stmt, areas: usize) -> Option<Stmt> {
    let mut again = setup.clone();
    let StmtKind::Machine {
        instruction: MachineInstruction::VaStart(start),
        inputs,
        ..
    } = &mut again.kind
    else {
        return None;
    };
    inputs.truncate(2 + areas);
    start.guarded = false;
    start.again = true;
    Some(again)
}

/// Hands `varargs` to each call that takes the list, with the `va_start`
/// that sets it up, when nothing else in the function sees the list, the
/// saved registers or the arguments on the stack. They are objects of their
/// own, which a callee cannot reach from the address of another local.
pub(super) fn recover(ir: &FunctionIr, layout: Variadic, facts: &Facts<'_>) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let any_callee = any_callee(ir.convention, layout);
    if !ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        any_callee && matches!(&stmt.kind, StmtKind::Call(_)) || (facts.takes_list)(stmt).is_some()
    }) || ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Unsupported { .. } | StmtKind::Call(Call { args: None, .. })
        ) || vlk_ir::ir::visit::statement_writes_register(stmt, sp)
    }) {
        return None;
    }
    let mut found = with_frame_addresses(ir, sp);
    found.variadic = true;
    let saves = crate::analysis::variadic::register_saves(&found);
    if saves.is_none() && layout.saves.is_some() {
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
    let fields = expanded[expanded.len() - layout.list.descriptor().fields.len()..]
        .iter()
        .map(|stmt| {
            let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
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
    let unread = unread_without_floats(&layout, saves.as_ref());
    let fields = fields
        .into_iter()
        .filter(|(at, _, _)| Some(*at - list.base) != unread)
        .collect();
    let search = Search {
        ir: &found,
        facts,
        layout,
        incoming,
        fields,
        any_callee,
        sp,
    };
    // First as if callees wrote nothing, which finds the lists; what the
    // calls take must then follow from the lists and the saves alone.
    let passed = search.passed(None)?;
    let size = layout.list.descriptor().size;
    let mut own: Vec<(i64, u8)> = Vec::new();
    for base in &passed.lists {
        own.push((*base, u8::try_from(size).ok()?));
    }
    let mut stores = Vec::new();
    if let Some(saves) = &saves {
        for (block, position) in &saves.stores {
            let StmtKind::Store { addr, width, .. } = &found.blocks[*block].stmts[*position].kind
            else {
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
    if checked.calls != passed.calls
        || checked.arguments != passed.arguments
        || checked.lists != passed.lists
    {
        return None;
    }
    let again = search.again(&passed.calls);
    list.base = match passed.lists.first() {
        Some(base) => *base,
        None => super::below_frame(&found, sp)?,
    };
    let count = areas.len();
    let setup = start(&found, &list, saves.as_ref(), areas)?;
    let taken = if layout.has_register_area() {
        address(sp, list.base)
    } else {
        Expr::Load {
            addr: Box::new(address(sp, list.base)),
            width: layout.list.descriptor().pointer,
            signed: false,
        }
    };
    for ((block, position), argument) in passed.calls.iter().zip(&passed.arguments) {
        if let StmtKind::Call(Call {
            args: Some(args), ..
        }) = &mut found.blocks[*block].stmts[*position].kind
        {
            args[*argument] = Expr::apply(Operation::VaList, vec![taken.clone()]);
        }
    }
    // The saves come before the calls, so their places stay.
    for (&(block, position), again) in passed.calls.iter().zip(again).rev() {
        if again {
            let restart = start_again(&setup, count)?;
            found.blocks[block].stmts.insert(position, restart);
        }
    }
    place(&mut found, saves.as_ref(), setup)?;
    for block in &mut found.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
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
pub(super) fn place(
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
