//! A list the function sets up and hands to a function that takes a
//! `va_list`, without reading an argument itself.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    Facts, List, ListLayout, Variadic, address, drop_unused_addresses, leaves_frame_open,
    mentions_arguments, normalize_addresses, observed, references_ranges, region::read_past,
    save_areas, saved_places, slot, start, unread_without_floats,
};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, MachineInstruction, Operation, Stmt, StmtKind};
use vlk_types::types::Convention;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Place {
    Register(RegisterIndex),
    Slot(i64, u8),
}

/// The constants and frame addresses that registers and frame slots hold. A register loaded
/// from a slot that is not known whole holds the load, as long as the slot keeps its bytes.
type Held = FxHashMap<Place, Expr>;

/// What the slot holds, where that is known whole or made of constants.
fn read(held: &Held, offset: i64, width: u8, big_endian: bool) -> Option<Expr> {
    let slots = held.iter().filter_map(|(place, value)| match place {
        Place::Slot(offset, width) => Some(((*offset, *width), value)),
        Place::Register(_) => None,
    });
    super::stored(slots, (offset, width), big_endian).filter(|value| {
        matches!(value, Expr::Const(..)) || held.contains_key(&Place::Slot(offset, width))
    })
}

/// How the function addresses its frame.
#[derive(Clone, Copy)]
struct Frame {
    sp: RegisterIndex,
    big_endian: bool,
    /// The bits of an address.
    address: u8,
}

fn value(held: &Held, expr: &Expr, frame: Frame) -> Option<Expr> {
    if let Some(offset) = slot(expr, frame.sp) {
        return Some(address(frame.sp, offset));
    }
    match expr {
        Expr::Const(..) => Some(expr.clone()),
        Expr::Reg { index, width } => match held.get(&Place::Register(*index))? {
            Expr::Load { .. } => None,
            constant @ Expr::Const(..) => Some(constant.clone().low(*width)),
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
            ..
        } => {
            let base = value(held, lhs, frame)?;
            let Expr::Const(by, _) = value(held, rhs, frame)? else {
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

/// The bytes of the frame that `expr` was loaded from and that are still there.
fn loaded(held: &Held, expr: &Expr, frame: Frame) -> Option<(i64, u8)> {
    let (load, bits) = match expr {
        Expr::Reg { index, width } => (held.get(&Place::Register(*index))?, *width),
        load => (load, 64),
    };
    let Expr::Load {
        addr,
        width,
        signed: false,
    } = load
    else {
        return None;
    };
    let from = slot(&value(held, addr, frame)?, frame.sp)?;
    (bits >= 8 * *width).then_some((from, *width))
}

/// Forgets the slots whose bytes `kept` does not name, and what was loaded from them.
fn keep_slots(held: &mut Held, sp: RegisterIndex, kept: impl Fn(i64, i64) -> bool) {
    held.retain(|place, value| {
        let bytes = match (place, value) {
            (Place::Slot(start, width), _) => Some((*start, *width)),
            (Place::Register(_), Expr::Load { addr, width, .. }) => {
                slot(addr, sp).map(|start| (start, *width))
            }
            _ => None,
        };
        bytes.is_none_or(|(start, width)| kept(start, start + i64::from(width)))
    });
}

/// Forgets every slot outside the `protected` ranges.
fn forget(held: &mut Held, sp: RegisterIndex, protected: &[(i64, i64)]) {
    keep_slots(held, sp, |start, end| {
        protected
            .iter()
            .any(|(from, to)| start >= *from && end <= *to)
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
    sp: RegisterIndex,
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
                let new = match known(held, new) {
                    Some(new @ Expr::Const(..)) => Some(new.low(dest.width)),
                    Some(new) => (dest.width >= self.frame().address).then_some(new),
                    None => loaded(held, new, self.frame())
                        .filter(|(_, width)| dest.width >= 8 * width)
                        .map(|(from, width)| Expr::load(address(self.sp, from), width)),
                };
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
                        forget(held, self.sp, protected);
                    }
                    return;
                };
                let end = i64::from(*width);
                // A copy of memory that is known in part, as a list with
                // padding is, leaves the same parts known.
                let copied: Vec<(Place, Expr)> = loaded(held, new, self.frame())
                    .filter(|(_, read)| read == width)
                    .into_iter()
                    .flat_map(|(from, _)| {
                        held.iter().filter_map(move |(place, value)| match place {
                            Place::Slot(start, size)
                                if *start >= from && start + i64::from(*size) <= from + end =>
                            {
                                Some((Place::Slot(at + start - from, *size), value.clone()))
                            }
                            _ => None,
                        })
                    })
                    .collect();
                let new = known(held, new);
                keep_slots(held, self.sp, |start, last| last <= at || start >= at + end);
                if new.is_none() {
                    held.extend(copied);
                }
                if let Some(new) = new {
                    let new = match new {
                        Expr::Const(..) => new.low(width.saturating_mul(8)),
                        new => new,
                    };
                    held.insert(Place::Slot(at, *width), new);
                }
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                if let Some(protected) = protected {
                    forget(held, self.sp, protected);
                }
                // The callee takes arguments from a list it gets the
                // address of.
                if self.by_reference()
                    && let Some((_, Some(at))) = self.argument(held, stmt)
                {
                    let end = at + self.layout.list.descriptor().size;
                    keep_slots(held, self.sp, |start, last| last <= at || start >= end);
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
            &self.ir.code.blocks,
            &vlk_ir::ir::cfg::Cfg::of(self.ir),
            [(0, Held::default())],
        );
        let mut calls = Vec::new();
        let mut arguments = Vec::new();
        let mut lists = Vec::new();
        for (block, (contents, held)) in self.ir.code.blocks.iter().zip(entry).enumerate() {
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
}

/// `value` with each register set once to a frame address read as that
/// address.
pub(crate) fn with_frame_addresses(ir: &FunctionIr, sp: RegisterIndex) -> FunctionIr {
    let mut ir = ir.clone();
    let address = vlk_arch::arch::pointer_bits(ir.isa);
    normalize_addresses(&mut ir, sp);
    let mut arguments = ir.declaration.convention.arguments();
    for block in &mut ir.code.blocks {
        // Only the first block has the arguments where they arrive.
        super::forward(
            &mut block.stmts,
            std::mem::take(&mut arguments),
            (sp, address),
        );
    }
    let mut set: BTreeMap<RegisterIndex, Option<Expr>> = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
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
    let known: Vec<(RegisterIndex, Expr)> = set
        .into_iter()
        .filter(|(register, _)| !live[0].contains(register))
        .filter_map(|(register, value)| Some((register, value?)))
        .collect();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        vlk_ir::ir::visit::replace_reads(stmt, &known);
    }
    normalize_addresses(&mut ir, sp);
    ir
}

/// Whether each statement of `later` may run after one of `earlier` has.
fn follow(ir: &FunctionIr, earlier: &[(usize, usize)], later: &[(usize, usize)]) -> Vec<bool> {
    let entered = vlk_ir::ir::cfg::Cfg::of(ir).after(earlier.iter().map(|(block, _)| *block));
    let mut first: FxHashMap<usize, usize> = FxHashMap::default();
    for &(block, position) in earlier {
        let first = first.entry(block).or_insert(position);
        *first = position.min(*first);
    }
    later
        .iter()
        .map(|(block, position)| {
            entered[*block] || first.get(block).is_some_and(|first| first < position)
        })
        .collect()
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
            ..
        } if list.layout.list.descriptor().pointer == 4 && **rhs == Expr::number(0xffff_ffff) => {
            bare(lhs, list)
        }
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match super::add(bare(lhs, list), bare(rhs, list)) {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } if *rhs == Expr::number(0) => *lhs,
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
/// it, or takes its address, and gives the copies of it that the calls took:
/// nothing else may refer to them.
pub(super) fn hand_on(
    ir: &mut FunctionIr,
    list: &List,
    facts: &Facts<'_>,
) -> Option<Vec<(i64, u8)>> {
    let descriptor = list.layout.list.descriptor();
    let any_callee = any_callee(ir.declaration.convention, list.layout);
    let whole = Expr::Load {
        addr: Box::new(address(list.sp, list.base)),
        width: descriptor.pointer,
        signed: false,
    };
    // A structure is passed as the address of a copy.
    let by_reference = matches!(list.layout.list, ListLayout::Aapcs64);
    let mut copies = Vec::new();
    for block in 0..ir.code.blocks.len() {
        let mut position = 0;
        while position < ir.code.blocks[block].stmts.len() {
            let stmts = &ir.code.blocks[block].stmts;
            let StmtKind::Call(Call {
                args: Some(args), ..
            }) = &stmts[position].kind
            else {
                position += 1;
                continue;
            };
            let takes = (facts.takes_list)(&stmts[position]);
            let holds =
                |arg: &Expr| bare(arg, list) == whole || in_list(&stmts[..position], list, arg);
            let mut copied_by = Vec::new();
            let mut named = Vec::new();
            for (argument, given) in args.iter().enumerate() {
                let by_value = match takes {
                    Some(takes) => takes == argument,
                    None => any_callee,
                };
                let at = slot(given, list.sp);
                if at == Some(list.base) {
                    let op = if by_value && list.layout.has_register_area() {
                        Operation::VaList
                    } else {
                        Operation::VaListAddress
                    };
                    named.push((argument, op, address(list.sp, list.base)));
                } else if by_value && !list.layout.has_register_area() && holds(given) {
                    named.push((argument, Operation::VaList, whole.clone()));
                } else if by_reference
                    && takes == Some(argument)
                    && let Some(at) = at
                    && let Some(stores) = copied(&stmts[..position], list, at)
                    && !read_past(
                        ir,
                        list,
                        (block, position + 1),
                        (list.stack(), descriptor.pointer),
                    )
                {
                    copies.push((at, u8::try_from(descriptor.size).ok()?));
                    copied_by = stores;
                    named.push((argument, Operation::VaList, address(list.sp, list.base)));
                }
            }
            let stmts = &mut ir.code.blocks[block].stmts;
            if let StmtKind::Call(Call {
                args: Some(args), ..
            }) = &mut stmts[position].kind
            {
                for (argument, op, taken) in named {
                    args[argument] = Expr::apply(op, vec![taken]);
                }
            }
            for store in &copied_by {
                stmts.remove(*store);
            }
            position = position + 1 - copied_by.len();
        }
    }
    Some(copies)
}

/// The calls that took a list and may have moved it, by the address of the list.
type Spent = FxHashMap<Expr, BTreeSet<(usize, usize)>>;

/// The list that is the value of `expr`, where that is what a call takes.
fn given(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Apply {
            op: Operation::VaList,
            args,
        } => match args.first()? {
            Expr::Load { addr, .. } => Some(addr),
            list => Some(list),
        },
        _ => None,
    }
}

/// The lists `stmt` reads an argument from, copies, or hands on.
fn uses(stmt: &Stmt) -> Vec<Expr> {
    match &stmt.kind {
        StmtKind::Machine {
            instruction: MachineInstruction::VaArg(_),
            inputs,
            ..
        } => inputs.clone(),
        StmtKind::Machine {
            instruction: MachineInstruction::VaCopy(_),
            inputs,
            ..
        } => inputs[1..].to_vec(),
        StmtKind::Call(_) => stmt
            .operands()
            .into_iter()
            .filter_map(|expr| match expr {
                Expr::Apply {
                    op: Operation::VaListAddress,
                    args,
                } => args.first(),
                expr => given(expr),
            })
            .cloned()
            .collect(),
        _ => Vec::new(),
    }
}

/// Leaves out the setup of each list but `first` that nothing uses, as one that the code
/// sets up only to copy what it knows to be in it.
pub(super) fn drop_unused(ir: &mut FunctionIr, first: &Expr) {
    loop {
        let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let mut used: FxHashSet<Expr> = stmts().flat_map(uses).collect();
        used.insert(first.clone());
        let unused = |stmt: &Stmt| {
            vlk_ir::ir::va_list::started(stmt).is_some_and(|list| !used.contains(list))
        };
        if !stmts().any(unused) {
            return;
        }
        for block in &mut ir.code.blocks {
            block.stmts.retain(|stmt| !unused(stmt));
        }
    }
}

/// Hands on by its address each list that the function goes on to use: a call that takes
/// the list itself leaves it with no defined value. None where a callee is declared to
/// take that, or a call that is has got no list.
pub(super) fn settle(ir: &mut FunctionIr, facts: &Facts<'_>) -> Option<()> {
    let mut calls = vlk_ir::ir::cfg::analysis(
        |spent: &mut Spent, at: vlk_ir::ir::cfg::Place, stmt: &Stmt| {
            if let Some(list) = vlk_ir::ir::va_list::started(stmt) {
                spent.remove(list);
            }
            for list in stmt.operands().into_iter().filter_map(given) {
                let calls = spent.entry(list.clone()).or_default();
                calls.insert((at.block, at.position));
            }
        },
        |known: &mut Spent, other: &Spent| {
            let mut grown = false;
            for (list, calls) in other {
                let known = known.entry(list.clone()).or_default();
                for call in calls {
                    grown |= known.insert(*call);
                }
            }
            grown
        },
    );
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let entries =
        vlk_ir::ir::cfg::forward(&mut calls, &ir.code.blocks, &cfg, [(0, Spent::default())]);
    let mut used: BTreeSet<((usize, usize), i64)> = BTreeSet::new();
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut taken = true;
    vlk_ir::ir::cfg::visit(&mut calls, &ir.code.blocks, &entries, |spent, _, stmt| {
        for list in uses(stmt) {
            let calls = spent.get(&list).into_iter().flatten();
            used.extend(calls.filter_map(|call| Some((*call, slot(&list, sp)?))));
        }
        if let Some(position) = (facts.takes_list)(stmt) {
            taken &= matches!(&stmt.kind, StmtKind::Call(Call { args: Some(args), .. })
                if args.get(position).and_then(given).is_some());
        }
    });
    if !taken {
        return None;
    }
    for ((block, position), list) in used {
        let stmt = &mut ir.code.blocks[block].stmts[position];
        if (facts.takes_list)(stmt).is_some() {
            return None;
        }
        for operand in stmt.operands_mut() {
            if let Expr::Apply { op, args } = operand
                && *op == Operation::VaList
                && slot(args.first()?, sp) == Some(list)
            {
                *op = Operation::VaListAddress;
            }
        }
        if stmt
            .operands()
            .into_iter()
            .filter_map(given)
            .any(|at| slot(at, sp) == Some(list))
        {
            return None;
        }
    }
    Some(())
}

/// The `va_start` that sets `list` up like the one `setup` does, past the first.
pub(super) fn start_again(setup: &Stmt, list: &List) -> Option<Stmt> {
    let mut again = setup.clone();
    let StmtKind::Machine {
        instruction: MachineInstruction::VaStart(start),
        inputs,
        ..
    } = &mut again.kind
    else {
        return None;
    };
    inputs.truncate(2 + start.layout.areas());
    inputs[0] = address(list.sp, list.base);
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
    let any_callee = any_callee(ir.declaration.convention, layout);
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            any_callee && matches!(&stmt.kind, StmtKind::Call(_))
                || (facts.takes_list)(stmt).is_some()
        })
        || leaves_frame_open(ir, sp)
    {
        return None;
    }
    let mut found = with_frame_addresses(ir, sp);
    found.declaration.variadic = true;
    let saves = crate::passes::register_saves::register_saves(&found);
    if saves.is_none() && layout.saves.is_some() {
        return None;
    }
    let mut list = List {
        floating: false,
        pair: false,
        layout,
        base: 0,
        sp,
        named: ir.declaration.params.len() as i64,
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
                Expr::Const(..) => value.clone().low(width.saturating_mul(8)),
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
    let stores = saved_places(&found, saves.as_ref(), sp)?;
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
    // The list C hands over is spent by a call, and has to start again before the next.
    let again = follow(&found, &passed.calls, &passed.calls);
    list.base = match passed.lists.first() {
        Some(base) => *base,
        None => super::below_frame(&found, sp)?,
    };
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
        }) = &mut found.code.blocks[*block].stmts[*position].kind
        {
            args[*argument] = Expr::apply(Operation::VaList, vec![taken.clone()]);
        }
    }
    // The saves come before the calls, so their places stay.
    for (&(block, position), again) in passed.calls.iter().zip(again).rev() {
        if again {
            let restart = start_again(&setup, &list)?;
            found.code.blocks[block].stmts.insert(position, restart);
        }
    }
    place(&mut found, saves.as_ref(), setup)?;
    for block in &mut found.code.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
                if slot(addr, sp).is_some_and(|at| own.iter().any(|(base, size)|
                    at >= *base && at + i64::from(*width) <= base + i64::from(*size))))
        });
    }
    crate::passes::dce::dce(&mut found);
    own.extend(stores);
    drop_unused_addresses(&mut found, sp, &own);
    let seen = observed(&found, |expr| {
        references_ranges(expr, sp, &own) || mentions_arguments(expr, incoming, sp)
    });
    (!seen).then_some(found)
}

/// Puts `setup` where the last register is saved, in place of the saves, or
/// at the start where none are. Nothing on the way there may change what it
/// saves.
pub(super) fn place(
    ir: &mut FunctionIr,
    saves: Option<&crate::passes::register_saves::RegisterSaves>,
    setup: Stmt,
) -> Option<()> {
    let Some(saves) = saves else {
        ir.entry_statements().insert(0, setup);
        return Some(());
    };
    let mut stores = saves.stores.clone();
    stores.sort_unstable();
    let last = *stores.last()?;
    let mut read = FxHashSet::default();
    for operand in setup.operands() {
        vlk_ir::ir::visit::collect_reads(operand, &mut read);
    }
    let changed = ir.code.blocks[..=last.0]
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
    let at = ir.code.blocks[last.0].stmts[last.1].at;
    ir.code.blocks[last.0].stmts[last.1] = setup.with_origin(at);
    for (block, position) in stores[..stores.len() - 1].iter().rev() {
        ir.code.blocks[*block].stmts.remove(*position);
    }
    if saves.guard {
        ir.code.blocks[0].stmts.pop();
    }
    Some(())
}

#[cfg(test)]
mod tests;
