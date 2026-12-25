//! The lists a function sets up after its first one, or once more: with
//! `va_start`, whose values the code may store again, or as copies of what
//! another list is. The bytes of the frame and the registers tell, however the
//! code stores them.

use rustc_hash::FxHashSet;

use vlk_ir::ir::cfg::Liveness;
use vlk_ir::ir::{Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};

use super::contents::{Byte, Contents, Frame, Value};
use super::registers::stand_for;
use super::{List, address, passed, reads_slots, slot};

enum Source {
    Start,
    Copy(i64),
}

struct Setup {
    block: usize,
    /// The stores that make it, the last one first.
    stores: Vec<usize>,
    list: i64,
    source: Source,
    /// What is known past the last store.
    known: Contents,
}

struct Search<'a> {
    ir: &'a FunctionIr,
    lists: &'a [List],
    frame: Frame,
    /// The bytes `va_start` gives a list, from where the list is.
    started: Vec<(i64, Byte)>,
    /// Those of the fields that every setup stores.
    set: FxHashSet<i64>,
}

impl Search<'_> {
    fn list(&self) -> &List {
        &self.lists[0]
    }

    fn size(&self) -> i64 {
        self.list().layout.list.descriptor().size
    }

    fn is_started(&self, known: &Contents, list: i64) -> bool {
        self.started
            .iter()
            .all(|(by, byte)| Frame::at(known, list + by) == *byte)
    }

    fn is_copy(&self, known: &Contents, list: i64, from: i64) -> bool {
        self.started
            .iter()
            .all(|(by, _)| Frame::at(known, list + by) == Frame::at(known, from + by))
    }

    /// Where a list is that a store of `value` at `at` gives its next argument on the
    /// stack, or a part of another list.
    fn proposed(&self, at: i64, value: &Value, width: u8) -> Option<i64> {
        let descriptor = self.list().layout.list.descriptor();
        let incoming = self.list().layout.incoming(self.list().named);
        let base = if width == descriptor.pointer
            && self.frame.points(value).is_some_and(|to| to >= incoming)
        {
            at - descriptor.stack
        } else {
            let Some(Byte::Frame(from)) = value[0] else {
                return None;
            };
            let from = from - self.frame.position(0, width);
            at - (from - self.lists.iter().find(|list| list.holds(from))?.base)
        };
        let end = base.checked_add(self.size()).filter(|end| *end <= 0)?;
        self.frame.apart(base, end).then_some(base)
    }

    /// The stores of `block` to the list at `base` up to the one at `last`, where they set
    /// all of it, nothing between them reads what a later one sets, and `from` stays.
    fn stores(
        &self,
        block: usize,
        last: usize,
        base: i64,
        from: Option<i64>,
    ) -> Option<Vec<usize>> {
        let mut left = self.set.clone();
        let mut stores = Vec::new();
        let mut set: Vec<(i64, u8)> = Vec::new();
        for (position, stmt) in self.ir.code.blocks[block].stmts[..=last]
            .iter()
            .enumerate()
            .rev()
        {
            let place = match &stmt.kind {
                StmtKind::Assign { .. } => None,
                StmtKind::Store { addr, width, .. } => match slot(addr, self.list().sp) {
                    Some(at) => Some((at, *width)),
                    None => break,
                },
                _ => break,
            };
            if let Some((at, width)) = place {
                let end = at + i64::from(width);
                let within = |list: i64| at < list + self.size() && end > list;
                if at >= base && end <= base + self.size() {
                    stores.push(position);
                    set.push((at, width));
                    left.retain(|by| !(at..end).contains(&(base + by)));
                    continue;
                }
                if within(base) || from.is_some_and(within) {
                    break;
                }
            }
            if stmt
                .operands()
                .into_iter()
                .any(|expr| reads_slots(expr, self.list().sp, &set))
            {
                break;
            }
        }
        left.is_empty().then_some(stores)
    }

    fn source(&self, before: &Contents, known: &Contents, list: i64) -> Option<Source> {
        if self.is_started(known, list) {
            return Some(Source::Start);
        }
        let from = self
            .lists
            .iter()
            .find(|from| from.base != list && self.is_copy(known, list, from.base))?;
        (!self.moves(before, list)).then_some(Source::Copy(from.base))
    }

    fn find(&self) -> Option<Setup> {
        let entries = self.frame.entries(self.ir);
        entries
            .into_iter()
            .enumerate()
            .find_map(|(block, entry)| self.find_in(block, entry?))
    }

    /// The first setup in `block`, up to the last store that leaves the list so.
    fn find_in(&self, block: usize, mut known: Contents) -> Option<Setup> {
        let mut lists: Vec<i64> = self.lists.iter().map(|list| list.base).collect();
        let mut found: Option<Setup> = None;
        for (position, stmt) in self.ir.code.blocks[block].stmts.iter().enumerate() {
            let StmtKind::Store { addr, value, width } = &stmt.kind else {
                if found.is_some() && !matches!(stmt.kind, StmtKind::Assign { .. }) {
                    break;
                }
                self.frame.step(&mut known, stmt);
                continue;
            };
            let to = slot(addr, self.list().sp);
            let value = self.frame.value(&known, value);
            let proposed = to.and_then(|to| self.proposed(to, &value, *width));
            lists.extend(proposed.filter(|list| !lists.contains(list)));
            let before = to.map(|_| known.clone());
            self.frame.step(&mut known, stmt);
            let (Some(to), Some(before)) = (to, before) else {
                continue;
            };
            let set = |list: &i64| (*list..list + self.size()).contains(&to);
            match &found {
                Some(setup) if set(&setup.list) => lists.retain(|list| *list == setup.list),
                Some(_) => continue,
                None => {}
            }
            for list in lists.iter().copied().filter(set) {
                let setup = self.source(&before, &known, list).and_then(|source| {
                    let from = match source {
                        Source::Start => None,
                        Source::Copy(from) => Some(from),
                    };
                    Some(Setup {
                        block,
                        stores: self.stores(block, position, list, from)?,
                        list,
                        source,
                        known: known.clone(),
                    })
                });
                match setup {
                    Some(setup) => {
                        found = Some(setup);
                        break;
                    }
                    None if found.is_some() => return found,
                    None => {}
                }
            }
        }
        found
    }

    /// Whether a store to `list` may be one that takes an argument: a list that is a
    /// pointer has nothing else to store then.
    fn moves(&self, before: &Contents, list: i64) -> bool {
        !self.list().layout.has_register_area()
            && self.lists.iter().any(|known| known.base == list)
            && matches!(Frame::at(before, list), Byte::Address(..))
    }
}

/// Puts `va_start` or `va_copy` in place of the stores that set a list up, for each list
/// of `lists` and each that is set up like one of them or from it, which `lists` then has
/// too. Gives the lists these start. `start` is the first `va_start`, and nothing that
/// does not name the bytes `saved` writes there.
pub(super) fn mark(
    ir: &mut FunctionIr,
    lists: &mut Vec<List>,
    start: &Stmt,
    saved: &[(i64, u8)],
) -> Vec<i64> {
    let mut marked = Vec::new();
    while let Some(setup) = next(ir, lists, start, saved) {
        let first = lists[0];
        let list = List {
            base: setup.list,
            ..first
        };
        let instruction = match setup.source {
            Source::Start => passed::start_again(start, &list),
            Source::Copy(from) => Some(Stmt::machine(
                MachineInstruction::VaCopy(first.layout.list),
                vec![address(first.sp, setup.list), address(first.sp, from)],
                Vec::new(),
            )),
        };
        let (Some(instruction), Some(last), Some(first)) =
            (instruction, setup.stores.first(), setup.stores.last())
        else {
            break;
        };
        let stmts = &mut ir.code.blocks[setup.block].stmts;
        stmts[*first] = instruction.with_origin(stmts[*first].at);
        for store in &setup.stores[..setup.stores.len() - 1] {
            stmts.remove(*store);
        }
        let past = last + 2 - setup.stores.len();
        load_again(ir, &list, (setup.block, past), &setup.known);
        if !lists.iter().any(|known| known.base == list.base) {
            lists.push(list);
        }
        if !marked.contains(&list.base) {
            marked.push(list.base);
        }
    }
    marked
}

fn next(ir: &FunctionIr, lists: &[List], start: &Stmt, saved: &[(i64, u8)]) -> Option<Setup> {
    let list = &lists[0];
    let descriptor = list.layout.list.descriptor();
    let frame = Frame::new(lists, saved, ir.big_endian);
    let mut known = Contents::default();
    let again = passed::start_again(start, list)?;
    frame.step(&mut known, &again);
    // Code that saves no floating-point register may leave their count unset.
    let unread = matches!(&start.kind, StmtKind::Machine {
        instruction: MachineInstruction::VaStart(start),
        ..
    } if start.floats == 0)
    .then(|| super::unread_field(&list.layout))
    .flatten();
    let bytes = |(at, width): &(i64, u8)| *at..at + i64::from(*width);
    let started = descriptor
        .fields
        .iter()
        .filter(|(at, _)| Some(*at) != unread)
        .flat_map(bytes)
        .map(|by| (by, Frame::at(&known, list.base + by)))
        .collect();
    let mut set: FxHashSet<i64> = bytes(&(descriptor.stack, descriptor.pointer)).collect();
    if let Some(count) = descriptor.offsets[0] {
        set.extend(bytes(&(count, descriptor.counter)));
    }
    Search {
        ir,
        lists,
        frame,
        started,
        set,
    }
    .find()
}

/// Loads each field of `list` before `(block, position)`, past its setup, into the registers that
/// stand for it and hold what the setup stores there, whether set before or for another setup.
fn load_again(
    ir: &mut FunctionIr,
    list: &List,
    (block, position): (usize, usize),
    known: &Contents,
) {
    let liveness = Liveness::of(ir);
    let mut live = liveness.at_end(block);
    for (at, stmt) in ir.code.blocks[block]
        .stmts
        .iter()
        .enumerate()
        .skip(position)
        .rev()
    {
        live.before(at, stmt);
    }
    let frame = Frame::new(std::slice::from_ref(list), &[], ir.big_endian);
    let mut loads = Vec::new();
    for (at, width) in list.fields() {
        let load = Expr::load(address(list.sp, at), width);
        let held = frame.value(known, &load);
        let constant = held
            .iter()
            .all(|byte| matches!(byte, Some(Byte::Number(_) | Byte::Address(..))));
        for index in stand_for(ir, list, (at, width)) {
            if constant && live.contains(index) && frame.value(known, &Expr::reg(index, 64)) == held
            {
                loads.push(Stmt::assign(RegRef { index, width: 64 }, load.clone()));
            }
        }
    }
    ir.code.blocks[block]
        .stmts
        .splice(position..position, loads);
}

#[cfg(test)]
mod tests;
