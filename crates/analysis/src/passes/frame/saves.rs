//! The saves and restores of the registers a function keeps for its caller.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::{link_register, stack_pointer};
use vlk_ir::ir::cfg::{Liveness, Place};
use vlk_ir::ir::frame::{Address, Base, Frame, State, Value};
use vlk_ir::ir::visit::{
    children, faults, reads_memory, statement_loads, statement_reads_register,
    statement_writes_register,
};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Select, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::CallKind;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// The register's value on entry is stored.
    Save(RegisterIndex),
    /// The register is loaded whole.
    Restore(RegisterIndex),
    /// Something is stored there.
    Set,
    /// Its address is stored in a slot that nothing reads.
    Linked,
    Other,
}

/// The slots registers are saved in, each with the register and the bytes stored.
type Slots = FxHashMap<Address, (RegisterIndex, u8)>;

struct Touch {
    address: Address,
    bytes: u8,
    place: Place,
    used: Use,
}

/// Removes the stores of a register's value on entry to a slot that nothing but loads
/// back into that register reads, and those loads: where one is the register's last use on
/// the way out, the caller finds in it what it left there.
///
/// A slot is taken to be reached by the addresses that name it. A pointer to another
/// object of the frame stays in that object.
pub fn elide_callee_saves(ir: &mut FunctionIr) {
    crate::observer::checked("passes::frame::elide_callee_saves", ir, elide)
}

fn elide(ir: &mut FunctionIr) {
    // Only a store of a whole register saves one, and a variable holds nothing on entry.
    let sp = stack_pointer(ir.isa);
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
            if *index != sp && *index < VARIABLE_BASE)
    }) {
        return;
    }
    let frame = Frame::of(ir);
    let (slots, popped) = saved_and_popped(ir, &frame);
    if slots.is_empty() {
        return;
    }
    let unread = unread_assignments(ir);
    let touches = touches(ir, &frame, &unread);
    // A call whose arguments are not known may read what was pushed for it.
    let passed = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| {
            !matches!(stmt.call(), Some(Call { args: None, .. }))
                && !matches!(&stmt.kind, StmtKind::Unsupported { .. })
        });
    let mut dropped: FxHashSet<Place> = FxHashSet::default();
    let mut saved = Vec::new();
    for (address, (register, bytes)) in slots {
        let round_trip: Vec<&Touch> = touches
            .iter()
            .filter(|touch| {
                touch.address.base == address.base
                    && !touch.address.apart(touch.bytes, address, bytes)
            })
            .collect();
        let popped = popped.iter().filter(|(place, other)| {
            *other == register && !round_trip.iter().any(|touch| touch.place == *place)
        });
        if !popped.clone().all(|(place, _)| unread.contains(place)) {
            continue;
        }
        // What a register that passes nothing holds on entry is of use to the caller alone.
        // Go's goroutine is one the function has a use for, such as a closure on its frame.
        let callers = !ir.declaration.convention.arguments().contains(&register)
            && ir.declaration.convention.goroutine() != Some(register)
            && !ir
                .declaration
                .params
                .iter()
                .any(|param| param.index == register);
        let whole = |touch: &&Touch| {
            touch.address == address
                && match touch.used {
                    Use::Save(other) | Use::Restore(other) => {
                        other == register && touch.bytes == bytes
                    }
                    // A frame set up for a callee links to where the frame pointer is saved.
                    Use::Linked => passed && callers,
                    Use::Set | Use::Other => false,
                }
        };
        if !round_trip.iter().all(whole) {
            continue;
        }
        let restores: Vec<Place> = round_trip
            .iter()
            .filter(|touch| touch.used == Use::Restore(register))
            .map(|touch| touch.place)
            .collect();
        // Such a register is stored for nothing where nothing loads it, as a push that only
        // aligns the stack does. What one that a call may change holds on entry is nothing a
        // callee could be passed.
        let idle = restores.is_empty()
            && (passed || ir.declaration.convention.clobbers_register(None, register))
            && callers;
        let last = |place: &Place| unread.contains(place) || returns_through(ir, *place, register);
        if !idle && !(!restores.is_empty() && restores.iter().all(last)) {
            let Some(overwritten) = kept_but_for_restores(ir, register, bytes, &restores, &unread)
            else {
                continue;
            };
            dropped.extend(overwritten);
        }
        dropped.extend(round_trip.iter().map(|touch| touch.place));
        dropped.extend(popped.map(|(place, _)| *place));
        if address.base == Base::Stack {
            saved.push(address.offset);
        }
    }
    saved.sort_unstable();
    for slot in saved {
        if !ir.frame.saved_slots.contains(&slot) {
            ir.frame.saved_slots.push(slot);
        }
    }
    if dropped.is_empty() {
        return;
    }
    for (block, body) in ir.code.blocks.iter_mut().enumerate() {
        let mut position = 0;
        body.stmts.retain(|_| {
            let place = Place { block, position };
            position += 1;
            !dropped.contains(&place)
        });
    }
}

/// The slots registers are saved in, and the restores that name none.
///
/// Where the function takes its stack pointer from elsewhere than its frame, as when it
/// comes back from another stack, those are the loads through one that is counted from there
/// or points at no known place, with the register each sets. The stack pointer may point into
/// the frame again there, and such a load is then the restore of a save.
fn saved_and_popped(ir: &FunctionIr, frame: &Frame) -> (Slots, Vec<(Place, RegisterIndex)>) {
    let sp = stack_pointer(ir.isa);
    let mut slots = Slots::default();
    let mut popped = Vec::new();
    let mut switches = FxHashSet::default();
    frame.visit(&ir.code.blocks, |state, place, stmt| match &stmt.kind {
        StmtKind::Assign { dest, value, .. } if dest.index == sp => {
            let mut framed = false;
            named(value, state, &mut |_| framed = true);
            if !framed {
                switches.insert(place);
            }
        }
        StmtKind::Assign {
            dest,
            value: Expr::Load { addr, .. },
            ..
        } if matches!(addr.as_ref(), Expr::Reg { index, .. } if *index == sp) => {
            popped.push((place, dest.index, state.value(addr).in_frame()));
        }
        StmtKind::Store {
            addr, value, width, ..
        } => {
            if let Some(register) = saved(value, sp, state)
                && let Some(address) = state.value(addr).in_frame()
            {
                slots.insert(address, (register, *width));
            }
        }
        _ => {}
    });
    let popped = popped
        .into_iter()
        .filter(|(_, _, from)| match from.map(|address| address.base) {
            Some(Base::Moved { at, .. }) => switches.contains(&at),
            Some(_) => false,
            None => !switches.is_empty(),
        })
        .map(|(place, register, _)| (place, register))
        .collect();
    (slots, popped)
}

/// The assignments to registers that nothing reads before they are set again.
fn unread_assignments(ir: &FunctionIr) -> FxHashSet<Place> {
    let liveness = Liveness::of(ir);
    let mut unread = FxHashSet::default();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        let mut live = liveness.at_end(block);
        for (position, stmt) in body.stmts.iter().enumerate().rev() {
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. } if !live.contains(dest.index)) {
                unread.insert(Place { block, position });
            }
            live.before(position, stmt);
        }
    }
    unread
}

/// The places in the frame the function reads, writes or names.
fn touches(ir: &FunctionIr, frame: &Frame, unread: &FxHashSet<Place>) -> Vec<Touch> {
    let sp = stack_pointer(ir.isa);
    let mut touches = Vec::new();
    let mut links = Vec::new();
    frame.visit(&ir.code.blocks, |state, place, stmt| {
        let mut reach = |address: Address, bytes: u8, used: Use| {
            touches.push(Touch {
                address,
                bytes,
                place,
                used,
            });
        };
        let mut touch = |address: &Expr, bytes: u8, used: Use| {
            if let Some(address) = state.value(address).in_frame() {
                reach(address, bytes, used);
            }
        };
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => touch(
                addr,
                *width,
                saved(value, sp, state).map_or(Use::Set, Use::Save),
            ),
            StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width, .. },
                ..
            } if dest.index != sp && state.value(addr).in_frame().is_some() => {
                touch(addr, *width, Use::Restore(dest.index));
                for (addr, width) in vlk_ir::ir::visit::loads(addr) {
                    touch(addr, width, Use::Other);
                }
                return;
            }
            _ => {}
        }
        let reached = stmt
            .machine_memory()
            .map(|(addr, accessed)| (addr, accessed.bytes));
        for (addr, width) in statement_loads(stmt).into_iter().chain(reached) {
            touch(addr, width, Use::Other);
        }
        // An address that is a value, not one that is loaded or stored through.
        let mut named =
            |expr: &Expr| named(expr, state, &mut |address| reach(address, 1, Use::Other));
        match &stmt.kind {
            StmtKind::Assign { dest, .. } if dest.index == sp || unread.contains(&place) => {}
            StmtKind::Store {
                addr, value, width, ..
            } if let Some(holder) = state.value(addr).in_frame() => {
                match state.value(value).in_frame() {
                    Some(address) => links.push((holder, *width, address, place)),
                    None => named(value),
                }
            }
            StmtKind::Brif { lhs, rhs, .. } => {
                compared([lhs, rhs], state).for_each(named);
            }
            _ => stmt.operands().into_iter().for_each(named),
        }
    });
    let link = |address: Address, place: Place, used: Use| Touch {
        address,
        bytes: 1,
        place,
        used,
    };
    while let Some(read) = links.iter().position(|&(holder, width, ..)| {
        touches.iter().any(|touch: &Touch| {
            touch.address.base == holder.base
                && !touch.address.apart(touch.bytes, holder, width)
                && !matches!(touch.used, Use::Save(_) | Use::Set)
                && !unread.contains(&touch.place)
        })
    }) {
        let (.., address, place) = links.swap_remove(read);
        touches.push(link(address, place, Use::Other));
    }
    let unread = links.into_iter();
    touches.extend(unread.map(|(.., address, place)| link(address, place, Use::Linked)));
    touches
}

fn saved(value: &Expr, sp: RegisterIndex, state: &State) -> Option<RegisterIndex> {
    let Expr::Reg { index, .. } = value else {
        return None;
    };
    let entry = Value::At(Address {
        base: Base::Entry(*index),
        offset: 0,
    });
    (*index != sp && state.value(value) == entry).then_some(*index)
}

/// Gives `see` the addresses in the frame that `expr` computes with. A sum names the place
/// its numbers lead to, wherever they stand in it, and its other terms count from there.
fn named(expr: &Expr, state: &State, see: &mut impl FnMut(Address)) {
    if let Some(address) = state.value(expr).in_frame() {
        see(address);
        return;
    }
    match expr {
        Expr::Load { addr, .. } if state.value(addr).in_frame().is_some() => {}
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            compared([lhs, rhs], state)
                .chain([then, els])
                .for_each(|part| named(part, state, see))
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        } => {
            let mut sum = Sum::default();
            sum.add(expr, state, /* subtracted */ false);
            if let Some(place) = sum.place {
                see(state.moved(place, sum.number).unwrap_or(place));
            }
            sum.rest
                .into_iter()
                .for_each(|term| named(term, state, see));
        }
        _ => children(expr)
            .into_iter()
            .for_each(|child| named(child, state, see)),
    }
}

/// The operands of a comparison but for addresses in the frame: comparing one, as with the
/// end of an array, or how far from one a pointer is, reaches nothing there.
fn compared<'a>(operands: [&'a Expr; 2], state: &'a State) -> impl Iterator<Item = &'a Expr> {
    let framed = |operand: &Expr| state.value(operand).in_frame().is_some();
    operands
        .into_iter()
        .filter(move |operand| !framed(operand))
        .map(move |operand| match operand {
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } if framed(rhs) => lhs.as_ref(),
            _ => operand,
        })
}

/// A place in the frame, a number and other terms that are added up.
#[derive(Default)]
struct Sum<'a> {
    place: Option<Address>,
    number: i64,
    rest: Vec<&'a Expr>,
}

impl<'a> Sum<'a> {
    fn add(&mut self, expr: &'a Expr, state: &State, subtracted: bool) {
        let value = state.value(expr);
        if let Some(number) = value.number() {
            let number = number as i64;
            self.number = if subtracted {
                self.number.wrapping_sub(number)
            } else {
                self.number.wrapping_add(number)
            };
        } else if let Some(place) = value.in_frame().filter(|_| !subtracted)
            && self.place.is_none()
        {
            self.place = Some(place);
        } else if let Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
            ..
        } = expr
            && value.in_frame().is_none()
        {
            self.add(lhs, state, subtracted);
            self.add(rhs, state, subtracted != (*op == BinOp::Sub));
        } else {
            self.rest.push(expr);
        }
    }
}

/// Whether after `restore` only tail calls read `register`, the link register, as the
/// function's own return would.
fn returns_through(ir: &FunctionIr, restore: Place, register: RegisterIndex) -> bool {
    let rest = &ir.code.blocks[restore.block].stmts[restore.position + 1..];
    link_register(ir.isa) == Some(register)
        && matches!(
            rest.last(),
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        )
        && rest.iter().all(|stmt| {
            matches!(
                stmt.call(),
                Some(Call {
                    kind: CallKind::Tail,
                    ..
                })
            ) || !statement_reads_register(stmt, register)
                && !statement_writes_register(stmt, register)
        })
}

/// The assignments that have to go for `register` to hold its value on entry throughout once
/// `restores`, each of the whole register, are gone: nothing reads what they set, but the
/// reads after a restore would find it. `None` where another statement sets the register.
fn kept_but_for_restores(
    ir: &FunctionIr,
    register: RegisterIndex,
    bytes: u8,
    restores: &[Place],
    unread: &FxHashSet<Place>,
) -> Option<Vec<Place>> {
    if restores.is_empty() || bytes < vlk_arch::arch::pointer_bytes(ir.isa) {
        return None;
    }
    let mut overwritten = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let place = Place { block, position };
            if !statement_writes_register(stmt, register) || restores.contains(&place) {
                continue;
            }
            match &stmt.kind {
                StmtKind::Assign { value, .. }
                    if unread.contains(&place) && !reads_memory(value) && !faults(value) =>
                {
                    overwritten.push(place);
                }
                _ => return None,
            }
        }
    }
    Some(overwritten)
}
