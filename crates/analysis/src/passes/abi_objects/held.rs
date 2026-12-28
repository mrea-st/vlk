//! Objects among the caller's stack arguments that the function indexes or whose address it
//! gives away. Each address in one is computed from a variable that holds where the object
//! starts, and what is computed from that is not followed.

use std::collections::BTreeSet;

use super::{
    Binding, Object, Origin, Source, State, address, block_entries, block_entries_with,
    entry_state, narrow_loads, origin, set_bindings, transfer, variables,
};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{address_terms, children, children_mut};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

struct Holder<'a> {
    objects: &'a [Object],
    /// The words of the stack that hold the addresses of the other objects.
    passed: &'a [i64],
    /// The places in each object an array starts at; none for a scalar, which no address the
    /// function computes lies in.
    arrays: &'a [Option<Vec<u64>>],
    bindings: &'a [Binding],
    pointer: u8,
    /// The registers that hold places of the function's own frame.
    frame: [RegisterIndex; 2],
    /// Where the memory of the function itself starts, 0 if it has none.
    lowest: i64,
    /// The words the function saves registers in, which no memory it indexes reaches into.
    saved: &'a [i64],
}

/// What the function takes an address in as a value.
#[derive(Default)]
struct Taken {
    objects: BTreeSet<usize>,
    /// The objects that end where such an address is the start of the next.
    before: BTreeSet<usize>,
    /// Whether it indexes memory of its own or takes an address there.
    own: bool,
    /// Whether such an address is where its own memory ends.
    own_end: bool,
}

/// Gives each of `objects`, all among the caller's stack arguments, a variable that holds its
/// address. `None` where an address may lie in more than one of them, or in none.
pub fn hold(
    ir: &mut FunctionIr,
    objects: &[Object],
    arrays: &[Option<Vec<u64>>],
) -> Option<Vec<Binding>> {
    if ir.declaration.variadic {
        return None;
    }
    let mut entry = entry_state(ir, objects)?;
    let entries = block_entries(ir, &entry)?;
    narrow_loads(ir, objects, &entries, &entry);
    let bindings = variables(ir, objects)?;
    let passed = read_passed_addresses(ir, objects, &bindings, &entries, &entry);
    entry.slots.clear();
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut holder = Holder {
        objects,
        passed: &passed,
        arrays,
        bindings: &bindings,
        pointer: vlk_arch::arch::pointer_bytes(ir.isa),
        frame: [sp, vlk_arch::arch::frame_pointer(ir.isa)],
        lowest: 0,
        saved: &ir.frame.saved_slots,
    };
    for (block, state) in ir.code.blocks.iter().zip(&entries) {
        let Some(mut state) = state.clone() else {
            continue;
        };
        for stmt in &block.stmts {
            for value in stmt.operands() {
                if !holder.moves_frame(stmt, &state) {
                    holder.lowest = holder.lowest.min(lowest(value, &state));
                }
            }
            transfer(stmt, &mut state);
        }
    }
    // An address a variable holds is followed no further.
    let mut taken = Taken::default();
    let entries = block_entries_with(ir, &entry, |stmt, state| {
        let mut stmt = stmt.clone();
        holder.statement(&mut stmt, state, &mut taken)?;
        transfer(&stmt, state);
        Some(())
    })?;
    let mut taken = Taken::default();
    let mut blocks = ir.code.blocks.clone();
    for (block, state) in blocks.iter_mut().zip(entries) {
        let mut state = state.unwrap_or_else(|| entry.clone());
        for stmt in &mut block.stmts {
            holder.statement(stmt, &state, &mut taken)?;
            transfer(stmt, &mut state);
        }
    }
    if !taken.before.is_disjoint(&taken.objects) || taken.own && taken.own_end {
        return None;
    }
    ir.code.blocks = blocks;
    set_bindings(ir, objects, &bindings);
    Some(bindings)
}

/// The lowest address of the stack among those `expr` computes, 0 where none is below it.
fn lowest(expr: &Expr, state: &State) -> i64 {
    match origin(expr, state) {
        Some(Origin::Stack(place)) => place.min(0),
        _ => (children(expr).into_iter())
            .map(|child| lowest(child, state))
            .min()
            .unwrap_or(0),
    }
}

/// Reads each address the caller passed on the stack from its variable; gives the words that
/// hold one.
fn read_passed_addresses(
    ir: &mut FunctionIr,
    objects: &[Object],
    bindings: &[Binding],
    entries: &[Option<State>],
    entry: &State,
) -> Vec<i64> {
    fn read(expr: &mut Expr, state: &State, passed: &[(i64, RegisterIndex)]) {
        if let Expr::Load { addr, width, .. } = expr
            && *width == state.pointer_bytes()
            && let Some(Origin::Stack(at)) = origin(addr, state)
            && let Some((_, register)) = passed.iter().find(|(slot, _)| *slot == at)
        {
            *expr = Expr::reg(*register, 64);
            return;
        }
        for child in children_mut(expr) {
            read(child, state, passed);
        }
    }
    let passed: Vec<_> = (objects.iter().zip(bindings))
        .filter_map(|(object, binding)| match object.source {
            Source::StackAddress(slot) => Some((slot, binding.register)),
            Source::Stack(_) | Source::Register(_) => None,
        })
        .collect();
    for (block, state) in ir.code.blocks.iter_mut().zip(entries) {
        let mut state = state.clone().unwrap_or_else(|| entry.clone());
        for stmt in &mut block.stmts {
            let original = stmt.clone();
            for value in stmt.operands_mut() {
                read(value, &state, &passed);
            }
            transfer(&original, &mut state);
        }
    }
    passed.into_iter().map(|(slot, _)| slot).collect()
}

/// The object an address is in, and how it stands to the others.
enum Place {
    /// It is the function's own, or one nothing is known of that it only reads.
    Elsewhere,
    /// It is in the object of this index, which starts here.
    Object(usize, i64),
}

impl Holder<'_> {
    /// The objects that are on the stack, with where they start and end there.
    fn placed(&self) -> impl Iterator<Item = (usize, i64, i64)> {
        (self.objects.iter().enumerate()).filter_map(|(index, object)| match object.source {
            Source::Stack(start) => Some((index, start, start + object.size as i64)),
            Source::Register(_) | Source::StackAddress(_) => None,
        })
    }

    /// Whether `stmt` sets a register of the frame, which may be where the arguments start.
    fn moves_frame(&self, stmt: &Stmt, state: &State) -> bool {
        matches!(&stmt.kind, StmtKind::Assign { dest, value }
            if self.frame.contains(&dest.index)
                && matches!(origin(value, state), Some(Origin::Stack(_))))
    }

    fn statement(&self, stmt: &mut Stmt, state: &State, taken: &mut Taken) -> Option<()> {
        if self.moves_frame(stmt, state) {
            return Some(());
        }
        match &mut stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                self.value(addr, Some(*width), state, taken)?;
                self.value(value, None, state, taken)?;
            }
            StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. } => return None,
            _ => {
                for value in stmt.operands_mut() {
                    self.value(value, None, state, taken)?;
                }
            }
        }
        Some(())
    }

    /// Computes the addresses of objects in `expr` from their variables, itself an address
    /// `accessed` in so many bytes or a value.
    fn value(
        &self,
        expr: &mut Expr,
        accessed: Option<u8>,
        state: &State,
        taken: &mut Taken,
    ) -> Option<()> {
        if let Expr::Load { addr, width, .. } = expr
            && !matches!(state.slot(addr, *width), Some(Origin::Stack(_)))
        {
            return self.value(addr, Some(*width), state, taken);
        }
        let mut terms = Vec::new();
        address_terms(expr, false, self.pointer, &mut terms);
        let (mut place, mut indexed) = (None, false);
        let mut sum = 0_i64;
        for (term, negative) in terms {
            match (term, origin(term, state)) {
                (Expr::Const(value, _), _) if negative => sum = sum.wrapping_sub(*value as i64),
                (Expr::Const(value, _), _) => sum = sum.wrapping_add(*value as i64),
                (_, Some(Origin::Stack(at))) if place.is_none() && !negative => place = Some(at),
                (_, Some(Origin::Stack(_))) => return None,
                _ => indexed = true,
            }
        }
        let object = match place {
            Some(place) => self.object(place.wrapping_add(sum), indexed, accessed, taken)?,
            None => Place::Elsewhere,
        };
        self.terms(expr, &object, state, taken)
    }

    /// Rewrites the terms of the sum `expr`, the one that is a place on the stack to lie in
    /// `object`.
    fn terms(
        &self,
        expr: &mut Expr,
        object: &Place,
        state: &State,
        taken: &mut Taken,
    ) -> Option<()> {
        if let Some(Origin::Stack(place)) = origin(expr, state) {
            if let Place::Object(index, start) = *object {
                let held = address(self.bindings[index].register, place - start);
                *expr = if self.pointer == 4 {
                    Expr::bin(BinOp::And, held, Expr::number(0xffff_ffff))
                } else {
                    held
                };
            }
            return Some(());
        }
        match expr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => {
                self.terms(lhs, object, state, taken)?;
                self.terms(rhs, object, state, taken)
            }
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } if matches!(**rhs, Expr::Const(..)) => self.terms(lhs, object, state, taken),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if self.pointer == 4 && matches!(**rhs, Expr::Const(0xffff_ffff, _)) => {
                self.terms(lhs, object, state, taken)
            }
            Expr::Load { addr, width, .. } => self.value(addr, Some(*width), state, taken),
            _ => {
                for child in children_mut(expr) {
                    self.value(child, None, state, taken)?;
                }
                Some(())
            }
        }
    }

    /// What the address `at` the stack lies in, which an index is added to if `indexed`.
    fn object(
        &self,
        at: i64,
        indexed: bool,
        accessed: Option<u8>,
        taken: &mut Taken,
    ) -> Option<Place> {
        let within = self
            .placed()
            .find(|(_, start, end)| (*start..*end).contains(&at));
        // The constant of an index may be part of the address, as of `a[i - 1]`.
        let next = (self.placed())
            .filter(|(index, start, _)| self.arrays[*index].is_some() && *start > at)
            .min_by_key(|(_, start, _)| *start);
        let word = i64::from(self.pointer);
        let first = (self.placed())
            .map(|(_, start, _)| start)
            .min()
            .unwrap_or(0);
        // The memory of the function's own ends where the arguments start. No array of its own
        // starts in the last word of it.
        let end = first.min(0);
        let own = self.lowest < end && at < end && (first >= 0 || at + word < first);
        // The end of an array of its own may be where the arguments start too.
        let unclear = self.lowest < end && at == end && !self.saved.contains(&(end - word));
        taken.own |= own && (indexed || accessed.is_none());
        taken.own_end |= unclear && (within.is_none() || accessed.is_none() && !indexed);
        if indexed {
            if within.is_none() && own {
                return Some(Place::Elsewhere);
            }
            let array = within
                .and_then(|(index, start, _)| Some((index, start, self.arrays[index].as_ref()?)));
            return match (array, next) {
                (Some((index, start, _)), None) => Some(Place::Object(index, start)),
                (Some((index, start, arrays)), Some(_)) => arrays
                    .contains(&at.abs_diff(start))
                    .then_some(Place::Object(index, start)),
                (None, next) => next.map(|(index, start, _)| Place::Object(index, start)),
            };
        }
        let end = at.checked_add(accessed.map_or(1, i64::from))?;
        if self
            .passed
            .iter()
            .any(|slot| at < slot + word && *slot < end)
        {
            return None;
        }
        if accessed.is_some() {
            return match within {
                Some((index, start, last)) => (end <= last).then_some(Place::Object(index, start)),
                None => self
                    .placed()
                    .all(|(_, start, last)| end <= start || last <= at)
                    .then_some(Place::Elsewhere),
            };
        }
        let before = self.placed().find(|(_, _, end)| *end == at);
        if within.is_some() {
            taken.before.extend(before.map(|(index, ..)| index));
        }
        let next = next.filter(|_| !unclear && !own);
        let Some((index, start, _)) = within.or(before).or(next) else {
            return Some(Place::Elsewhere);
        };
        taken.objects.insert(index);
        Some(Place::Object(index, start))
    }
}
