//! Arguments a compiler takes from their saved registers without moving the list past them,
//! as nothing reads the list after.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::contents::{Contents, Frame};
use super::{
    List, add, address, fresh_register, mentions_list, reads_slots, saved_places, sets_up, slot,
    unread_without_floats,
};
use crate::passes::register_saves::{RegisterSaves, register_saves, with_saves_read};
use vlk_ir::ir::cfg::{Cfg, UnusedStarts};
use vlk_ir::ir::semantics;
use vlk_ir::ir::{Block, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::variadic::ListLayout;

/// The width and the sign of a load.
type Form = (u8, bool);

/// What the ways to a place took from the list.
#[derive(Clone, PartialEq)]
struct Taken {
    /// How many arguments; none where that differs.
    count: Option<usize>,
    /// How each was loaded, and into which register, where all ways did it alike.
    read: Vec<Option<(Form, RegisterIndex)>>,
}

impl Taken {
    fn meet(&mut self, other: &Self) {
        if self.count != other.count {
            self.count = None;
        }
        self.read.truncate(other.read.len());
        for (read, other) in self.read.iter_mut().zip(&other.read) {
            if read != other {
                *read = None;
            }
        }
    }
}

/// `ir` with the list moved past each argument just before the code takes it, and the start of
/// the block the setup then runs on to. None where the code uses the list itself, or may take
/// the arguments in another order.
pub(super) fn moved(
    ir: &FunctionIr,
    list: &List,
    used: &mut FxHashSet<RegisterIndex>,
) -> Option<(FunctionIr, Option<u64>)> {
    let mut moved = with_saves_read(ir).unwrap_or_else(|| ir.clone());
    let saves = register_saves(&moved)?;
    let saved = saved_places(&moved, Some(&saves), list.sp)?;
    read_list(
        &mut moved,
        list,
        &Frame::new(&[*list], &saved, ir.big_endian),
    );
    super::propagate_frame_addresses(&mut moved, list.layout, list.sp);
    crate::passes::dce::dce(&mut moved);
    let saves = register_saves(&moved)?;
    let setup = setup(&moved, list, &saves)?;
    let slots = |registers: &[RegisterIndex]| -> Vec<(i64, u8)> {
        let places = registers
            .iter()
            .map_while(|register| place(&moved, &saves, *register, list.sp));
        places.map(|at| (at, 8)).collect()
    };
    let classes = [
        (false, slots(&saves.unnamed)),
        (true, slots(&saves.unnamed_floats)),
    ];
    let saved = saved_places(&moved, Some(&saves), list.sp)?;
    for block in &mut moved.code.blocks {
        block.stmts.retain(|stmt| !sets_up(list, stmt));
    }
    let mut stmts = moved.code.blocks.iter().flat_map(|block| &block.stmts);
    if stmts.any(|stmt| (stmt.operands().into_iter()).any(|expr| mentions_list(expr, list))) {
        return None;
    }
    let home = if saves.guard { 2 } else { 0 };
    let taken: Vec<(i64, u8)> = classes
        .iter()
        .flat_map(|(_, slots)| slots)
        .copied()
        .collect();
    let own = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store {
            addr,
            value: Expr::Reg { .. },
            width,
        } => slot(addr, list.sp).is_some_and(|at| saved.contains(&(at, *width))),
        _ => false,
    };
    let first = set_up_first(
        &mut moved.code.blocks.get_mut(home)?.stmts,
        setup,
        list.sp,
        &own,
        &taken,
    );
    let mut any = false;
    for (floating, slots) in classes {
        any |= take_all(&mut moved, &List { floating, ..*list }, &slots, used)?;
    }
    if !any {
        return None;
    }
    let mut rest = super::split_after_setup(&mut moved, list.layout, home, list.sp);
    if first < moved.code.blocks[home].stmts.len() {
        let stmts = moved.code.blocks[home].stmts.split_off(first);
        if rest.is_none() {
            let start = UnusedStarts::of(ir).take();
            let empty = Block {
                start,
                stmts: Vec::new(),
            };
            moved.code.blocks.insert(home + 1, empty);
            rest = Some(start);
        }
        moved.code.blocks[home + 1].stmts.splice(0..0, stmts);
    }
    Some((moved, rest))
}

/// Where `saves` keep `register`.
fn place(
    ir: &FunctionIr,
    saves: &RegisterSaves,
    register: RegisterIndex,
    sp: RegisterIndex,
) -> Option<i64> {
    saves.stores.iter().find_map(|(block, position)| {
        match &ir.code.blocks[*block].stmts[*position].kind {
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                ..
            } if *index == register => slot(addr, sp),
            _ => None,
        }
    })
}

/// The stores that set the list up, where the code has them all.
fn setup(ir: &FunctionIr, list: &List, saves: &RegisterSaves) -> Option<Vec<Stmt>> {
    let descriptor = list.layout.list.descriptor();
    let areas = super::save_areas(ir, Some(saves), list)?;
    let incoming = address(list.sp, list.layout.incoming(list.named));
    let mut fields = vec![(descriptor.stack, descriptor.pointer, incoming)];
    fields.extend((descriptor.tops.into_iter().zip(areas)).map(|(at, area)| {
        let pointer = descriptor.pointer;
        (at, pointer, area)
    }));
    for floating in [false, true] {
        let class = List { floating, ..*list };
        let at = descriptor.offsets[usize::from(floating)]?;
        let count = if floating && !saves.floats && list.layout.list == ListLayout::Aapcs64 {
            0
        } else {
            class.first()
        };
        fields.push((at, descriptor.counter, class.counter(count)));
    }
    let unread = unread_without_floats(&list.layout, Some(saves));
    let given = |at: i64, width: u8, value: &Expr| {
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts.into_iter().any(|stmt| match &stmt.kind {
            StmtKind::Store {
                addr,
                value: stored,
                width: whole,
            } => {
                let Some(by) = slot(addr, list.sp).map(|start| list.base + at - start) else {
                    return false;
                };
                match (stored, value) {
                    (Expr::Const(stored, _), Expr::Const(value, _)) => {
                        (0..=i64::from(*whole) - i64::from(width)).contains(&by)
                            && stored >> (8 * by) & semantics::mask(8 * u32::from(width)) == *value
                    }
                    _ => {
                        by == 0 && *whole == width && slot(stored, list.sp) == slot(value, list.sp)
                    }
                }
            }
            _ => false,
        })
    };
    fields
        .into_iter()
        .filter(|(at, ..)| Some(*at) != unread)
        .map(|(at, width, value)| {
            given(at, width, &value)
                .then(|| Stmt::store(address(list.sp, list.base + at), value, width))
        })
        .collect()
}

/// Moves `list` past each argument of its class that `ir` takes from `slots`, and tells whether
/// there is one. None where it may take them in another order.
fn take_all(
    ir: &mut FunctionIr,
    list: &List,
    slots: &[(i64, u8)],
    used: &mut FxHashSet<RegisterIndex>,
) -> Option<bool> {
    let cfg = Cfg::of(ir);
    let none = Taken {
        count: Some(0),
        read: Vec::new(),
    };
    let mut entries: Vec<Option<Taken>> = vec![None; ir.code.blocks.len()];
    entries[0] = Some(none);
    let mut any = false;
    let mut ends = Vec::new();
    for &block in cfg.order() {
        let mut taken = entries[block].clone()?;
        let mut stmts = Vec::new();
        for mut stmt in std::mem::take(&mut ir.code.blocks[block].stmts) {
            let mut loads = FxHashMap::default();
            for operand in stmt.operands() {
                find(operand, list, slots, &mut loads)?;
            }
            if let Some(last) = loads.keys().max() {
                any = true;
                let known = taken.read.len();
                if *last >= known && taken.count != Some(known) {
                    return None;
                }
                for argument in known..=*last {
                    let form = loads.get(&argument).copied().unwrap_or((8, false));
                    let register = fresh_register(used)?;
                    stmts.extend(take(list, argument, form, register)?);
                    taken.read.push(Some((form, register)));
                }
                taken.count = taken.count.map(|_| taken.read.len());
                if !cfg.landing_pads(block).is_empty() {
                    return None;
                }
            }
            for (argument, form) in loads {
                let (width, _) = taken.read[argument]?.0;
                if taken.read[argument]?.0 != form && (form.0 >= width || form.1) {
                    return None;
                }
            }
            for operand in stmt.operands_mut() {
                replace(operand, list.sp, slots, &taken.read);
            }
            stmts.push(stmt);
        }
        ir.code.blocks[block].stmts = stmts;
        for &after in &cfg.successors[block] {
            match &mut entries[after] {
                Some(entry) => entry.meet(&taken),
                entry => *entry = Some(taken.clone()),
            }
        }
        ends.push((block, entries[block].clone()));
    }
    // A way back brings nothing that was not known where it leads.
    let settled = ends.iter().all(|(block, entry)| entries[*block] == *entry);
    settled.then_some(any)
}

/// Reads what is known of the list where the code reads it, and leaves out what the code never
/// does then, as where no register is left.
fn read_list(ir: &mut FunctionIr, list: &List, frame: &Frame) {
    fn read(expr: &mut Expr, list: &List, frame: &Frame, known: &Contents) -> bool {
        let from_list = |addr: &Expr| {
            let at = frame.points(&frame.value(known, addr));
            at.is_some_and(|at| list.holds(at))
        };
        let value = match expr {
            Expr::Reg { .. } if slot(expr, list.sp).is_none() => frame.known(known, expr),
            Expr::Load { addr, .. } if from_list(addr) => frame.known(known, expr),
            _ => None,
        };
        match value {
            Some(value) => {
                *expr = value;
                true
            }
            None => (vlk_ir::ir::visit::children_mut(expr).into_iter())
                .fold(false, |any, child| read(child, list, frame, known) | any),
        }
    }
    // What is read tells more, and a way the code never takes may bring another value.
    let mut again = true;
    while again {
        again = false;
        let entries = frame.entries(ir);
        for (block, entry) in ir.code.blocks.iter_mut().zip(entries) {
            let Some(mut known) = entry else { continue };
            for stmt in &mut block.stmts {
                for operand in stmt.operands_mut() {
                    again |= read(operand, list, frame, &known);
                }
                frame.step(&mut known, stmt);
            }
            again |= drop_decided_branch(block).is_some();
        }
    }
    let graph = Cfg::of(ir);
    let mut reached = graph.reached().iter();
    ir.code.blocks.retain(|_| reached.next() == Some(&true));
}

/// Leaves out the branch `block` ends in where it compares two constants.
fn drop_decided_branch(block: &mut Block) -> Option<()> {
    let number = |expr: &Expr| vlk_ir::ir::semantics::evaluate(expr, &|_| None);
    let StmtKind::Brif {
        cond,
        width,
        lhs,
        rhs,
        target,
    } = &block.stmts.last()?.kind
    else {
        return None;
    };
    let (lhs, rhs, target) = (number(lhs)?, number(rhs)?, *target);
    let taken = vlk_ir::ir::semantics::holds(*cond, lhs, rhs, u32::from(*width));
    block.stmts.pop();
    block.stmts.extend(taken.then(|| Stmt::branch(target)));
    Some(())
}

/// Puts `setup` before what first takes an argument in the block `stmts`, and gives how many
/// statements come before that. The saves in it, which `own` tells, come first: a compiler may
/// mix them with other code.
fn set_up_first(
    stmts: &mut Vec<Stmt>,
    setup: Vec<Stmt>,
    sp: RegisterIndex,
    own: &dyn Fn(&Stmt) -> bool,
    slots: &[(i64, u8)],
) -> usize {
    let ends = |stmt: &Stmt| {
        let sets = match &stmt.kind {
            StmtKind::Assign { .. } => true,
            StmtKind::Store { addr, .. } => slot(addr, sp).is_some(),
            _ => false,
        };
        let mut operands = stmt.operands().into_iter();
        !sets || operands.any(|expr| reads_slots(expr, sp, slots))
    };
    let first = stmts.iter().position(ends).unwrap_or(stmts.len());
    let (mut before, mut after) = (Vec::new(), Vec::new());
    for (position, stmt) in std::mem::take(stmts).into_iter().enumerate() {
        if position < first || own(&stmt) {
            before.push(stmt);
        } else {
            after.push(stmt);
        }
    }
    before.extend(setup);
    let start = before.len();
    before.append(&mut after);
    *stmts = before;
    start
}

/// The statements that move the list past `argument` and load it into `register`.
fn take(
    list: &List,
    argument: usize,
    (width, signed): Form,
    register: RegisterIndex,
) -> Option<[Stmt; 2]> {
    let descriptor = list.layout.list.descriptor();
    let at = list.first() + list.step() * argument as i64;
    let area = Expr::load(
        address(
            list.sp,
            list.base + descriptor.tops[usize::from(list.floating)],
        ),
        descriptor.pointer,
    );
    let load = Expr::Load {
        addr: Box::new(add(area, Expr::number(at as u64))),
        width,
        signed,
    };
    let count = address(list.sp, list.offset()?);
    Some([
        Stmt::store(count, list.counter(at + list.step()), descriptor.counter),
        Stmt::assign(RegRef::new(register, 64), load),
    ])
}

/// Puts the arguments `expr` loads from `slots` in `found`; none where it reads one otherwise.
fn find(
    expr: &Expr,
    list: &List,
    slots: &[(i64, u8)],
    found: &mut FxHashMap<usize, Form>,
) -> Option<()> {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(argument) = argument(addr, list.sp, slots)
    {
        let form = (*width, *signed);
        let same = *found.entry(argument).or_insert(form) == form;
        return (same && list.argument_width(*width)).then_some(());
    }
    if let Expr::Load { .. } = expr
        && reads_slots(expr, list.sp, slots)
    {
        return None;
    }
    (vlk_ir::ir::visit::children(expr).into_iter())
        .try_for_each(|child| find(child, list, slots, found))
}

fn argument(addr: &Expr, sp: RegisterIndex, slots: &[(i64, u8)]) -> Option<usize> {
    let at = slot(addr, sp)?;
    slots.iter().position(|(start, _)| *start == at)
}

/// Reads the registers in `read` in place of the slots they were loaded from.
fn replace(
    expr: &mut Expr,
    sp: RegisterIndex,
    slots: &[(i64, u8)],
    read: &[Option<(Form, RegisterIndex)>],
) {
    if let Expr::Load { addr, width, .. } = expr
        && let Some(argument) = argument(addr, sp, slots)
        && let Some(((whole, _), register)) = read[argument]
    {
        let bits = if *width < whole { 8 * *width } else { 64 };
        *expr = Expr::reg(register, bits);
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        replace(child, sp, slots, read);
    }
}
