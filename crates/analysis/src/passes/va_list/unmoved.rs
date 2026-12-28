//! Arguments a compiler takes from their saved registers without moving the list past them,
//! as nothing reads the list after.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::{List, add, address, fresh_register, mentions_list, reads_slots, sets_up, slot};
use crate::passes::register_saves::register_saves;
use vlk_ir::ir::cfg::{self, Cfg, UnusedStarts};
use vlk_ir::ir::{Block, Expr, FunctionIr, RegRef, Stmt, StmtKind};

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
    let mut moved = ir.clone();
    read_setup(&mut moved, list);
    super::propagate_frame_addresses(&mut moved, list.layout, list.sp);
    let saves = register_saves(&moved)?;
    let place = |register: &RegisterIndex| {
        saves.stores.iter().find_map(|(block, position)| {
            match &moved.code.blocks[*block].stmts[*position].kind {
                StmtKind::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if index == register => slot(addr, list.sp),
                _ => None,
            }
        })
    };
    let slots: Vec<(i64, u8)> = (saves.unnamed.iter())
        .map_while(place)
        .map(|at| (at, 8))
        .collect();
    let uses_list = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store { value, .. } if sets_up(list, stmt) => mentions_list(value, list),
        _ => (stmt.operands().into_iter()).any(|expr| mentions_list(expr, list)),
    };
    let mut stmts = moved.code.blocks.iter().flat_map(|block| &block.stmts);
    if saves.guard || stmts.any(uses_list) {
        return None;
    }
    let first = set_up_first(&mut moved.code.blocks, list, &saves.stores, &slots);
    let cfg = Cfg::of(&moved);
    let none = Taken {
        count: Some(0),
        read: Vec::new(),
    };
    let mut entries: Vec<Option<Taken>> = vec![None; moved.code.blocks.len()];
    entries[0] = Some(none);
    let mut any = false;
    let mut ends = Vec::new();
    for &block in cfg.order() {
        let mut taken = entries[block].clone()?;
        let mut stmts = Vec::new();
        for mut stmt in std::mem::take(&mut moved.code.blocks[block].stmts) {
            let mut loads = FxHashMap::default();
            for operand in stmt.operands() {
                find(operand, list.sp, &slots, &mut loads)?;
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
                replace(operand, list.sp, &slots, &taken.read);
            }
            stmts.push(stmt);
        }
        moved.code.blocks[block].stmts = stmts;
        for &after in &cfg.successors[block] {
            match &mut entries[after] {
                Some(entry) => entry.meet(&taken),
                entry => *entry = Some(taken.clone()),
            }
        }
        ends.push((block, entries[block].clone()));
    }
    // A way back brings nothing that was not known where it leads.
    if !any || ends.iter().any(|(block, entry)| entries[*block] != *entry) {
        return None;
    }
    let mut rest = super::split_after_setup(&mut moved, list.layout, 0, list.sp);
    if first < moved.code.blocks[0].stmts.len() {
        let stmts = moved.code.blocks[0].stmts.split_off(first);
        if rest.is_none() {
            let start = UnusedStarts::of(ir).take();
            let empty = Block {
                start,
                stmts: Vec::new(),
            };
            moved.code.blocks.insert(1, empty);
            rest = Some(start);
        }
        moved.code.blocks[1].stmts.splice(0..0, stmts);
    }
    Some((moved, rest))
}

/// Reads each field of the list that the code writes once, with a value known on entry, as that
/// value, and leaves out what the code never does then, as where no register is left.
fn read_setup(ir: &mut FunctionIr, list: &List) {
    fn read(expr: &mut Expr, sp: RegisterIndex, fields: &[((i64, u8), Expr)]) {
        if let Expr::Load {
            addr,
            width,
            signed: false,
        } = expr
            && let Some(at) = slot(addr, sp)
            && let Some((_, value)) = fields.iter().find(|(field, _)| *field == (at, *width))
        {
            *expr = value.clone();
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            read(child, sp, fields);
        }
    }
    let fields = (list.fields().into_iter())
        .filter_map(|field| Some((field, written_once(ir, list.sp, field)?)))
        .collect::<Vec<_>>();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            read(operand, list.sp, &fields);
        }
    }
    let step = |held: &mut Vec<(RegisterIndex, Expr)>, _, stmt: &Stmt| {
        let value = match &stmt.kind {
            StmtKind::Assign { dest, value } if dest.width == 64 => {
                let found = vlk_ir::ir::visit::substitute_values(value.clone(), held);
                known(&found, list.sp).then_some((dest.index, found))
            }
            _ => None,
        };
        held.retain(|(register, _)| !vlk_ir::ir::visit::statement_writes_register(stmt, *register));
        held.extend(value);
    };
    let mut analysis = cfg::analysis(step, |held: &mut Vec<_>, other: &Vec<_>| {
        let before = held.len();
        held.retain(|value| other.contains(value));
        held.len() != before
    });
    // A way the code never takes may bring another value, so each branch that goes has them
    // found anew.
    loop {
        let graph = Cfg::of(ir);
        let blocks = &ir.code.blocks;
        let entries = cfg::forward(&mut analysis, blocks, &graph, [(0, Vec::new())]);
        let mut replaced = blocks.clone();
        cfg::visit(&mut analysis, blocks, &entries, |held, at, _| {
            let stmt = &mut replaced[at.block].stmts[at.position];
            vlk_ir::ir::visit::replace_reads(stmt, held);
        });
        let decided = replaced.iter_mut().filter_map(drop_decided_branch).count();
        ir.code.blocks = replaced;
        if decided == 0 {
            break;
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

/// What `field` of the frame holds from its only store on, where that is known on entry.
fn written_once(ir: &FunctionIr, sp: RegisterIndex, (at, bytes): (i64, u8)) -> Option<Expr> {
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut stores = stmts.filter_map(|stmt| match &stmt.kind {
        StmtKind::Store { addr, value, width } => {
            let start = slot(addr, sp)?;
            let end = start.checked_add(i64::from(*width))?;
            (start < at + i64::from(bytes) && at < end).then_some(((start, *width), value))
        }
        _ => None,
    });
    let (written, value) = stores.next()?;
    let only = stores.next().is_none() && written == (at, bytes) && known(value, sp);
    only.then(|| value.clone())
}

/// Whether `value` is known on entry.
fn known(value: &Expr, sp: RegisterIndex) -> bool {
    matches!(value, Expr::Const(..)) || slot(value, sp).is_some()
}

/// Puts the saves and the setup of the list, whose values are known on entry, before what first
/// takes an argument in the first block, and gives how many statements come before that. A
/// compiler sets a list up only on the ways that read it.
fn set_up_first(
    blocks: &mut [Block],
    list: &List,
    saves: &[(usize, usize)],
    slots: &[(i64, u8)],
) -> usize {
    let ends = |stmt: &Stmt| {
        let sets = match &stmt.kind {
            StmtKind::Assign { .. } => true,
            StmtKind::Store { addr, .. } => slot(addr, list.sp).is_some(),
            _ => false,
        };
        let mut operands = stmt.operands().into_iter();
        !sets || operands.any(|expr| reads_slots(expr, list.sp, slots))
    };
    let mut setup = Vec::new();
    for (at, block) in blocks.iter_mut().enumerate() {
        let first = block.stmts.iter().position(ends);
        let (mut before, mut after) = (Vec::new(), Vec::new());
        for (position, stmt) in std::mem::take(&mut block.stmts).into_iter().enumerate() {
            let known =
                matches!(&stmt.kind, StmtKind::Store { value, .. } if known(value, list.sp));
            let late = at != 0 || first.is_some_and(|first| position >= first);
            if late && known && sets_up(list, &stmt) {
                setup.push(stmt);
            } else if at != 0 || late && !saves.contains(&(0, position)) {
                after.push(stmt);
            } else {
                before.push(stmt);
            }
        }
        before.append(&mut after);
        block.stmts = before;
    }
    let block = &mut blocks[0].stmts;
    let first = block.iter().position(ends).unwrap_or(block.len());
    let start = first + setup.len();
    block.splice(first..first, setup);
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
    let at = 8 * (list.named + argument as i64);
    let area = Expr::load(
        address(list.sp, list.base + descriptor.tops[0]),
        descriptor.pointer,
    );
    let load = Expr::Load {
        addr: Box::new(add(area, Expr::number(at as u64))),
        width,
        signed,
    };
    let count = address(list.sp, list.offset()?);
    Some([
        Stmt::store(count, list.counter(at + 8), descriptor.counter),
        Stmt::assign(RegRef::new(register, 64), load),
    ])
}

/// Puts the arguments `expr` loads from `slots` in `found`; none where it reads one otherwise.
fn find(
    expr: &Expr,
    sp: RegisterIndex,
    slots: &[(i64, u8)],
    found: &mut FxHashMap<usize, Form>,
) -> Option<()> {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(argument) = argument(addr, sp, slots)
    {
        let form = (*width, *signed);
        let same = *found.entry(argument).or_insert(form) == form;
        return (same && matches!(width, 4 | 8)).then_some(());
    }
    if let Expr::Load { .. } = expr
        && reads_slots(expr, sp, slots)
    {
        return None;
    }
    (vlk_ir::ir::visit::children(expr).into_iter())
        .try_for_each(|child| find(child, sp, slots, found))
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
