//! A store the rewritten side makes in place of narrower ones the original makes one after
//! the other.

use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{count_register, for_each_write, reads_memory};
use vlk_ir::ir::{BinOp, Block, Expr, RegRef, Stmt, StmtKind};

use super::Application;
use super::run::observable;

/// `application` with each such store written as the stores it replaces, of the parts of its
/// value, in the original's order, where it stands. The parts lie apart, so in any order
/// they leave the bytes the one store does, with nothing between them to see fewer. What
/// the original does between its stores the rewritten side still does before or after them
/// all, where it reads what memory holds there.
pub(super) fn stores_split(application: &Application) -> Option<Application> {
    let mut split = application.clone();
    let stmts = application
        .before
        .iter()
        .chain(&application.after)
        .flat_map(|block| &block.stmts);
    let named = vlk_ir::ir::visit::statements_registers(stmts);
    let mut fresh = named.into_iter().max().unwrap_or(0).checked_add(1)?;
    let mut changed = false;
    for (index, old) in application.before.iter().enumerate() {
        let new = split.after.get_mut(index)?;
        for (at, parts) in joined(old, new, application.pointer_bits())
            .into_iter()
            .rev()
        {
            let written = apart(&new.stmts[at], &parts, application.big_endian, fresh)?;
            if let Some(offsets) = split
                .frames
                .as_mut()
                .and_then(|frames| frames.after.get_mut(index))
            {
                let offset = *offsets.get(at)?;
                offsets.splice(at..=at, written.iter().map(|_| offset));
            }
            new.stmts.splice(at..=at, written);
            fresh = fresh.checked_add(2)?;
            changed = true;
        }
    }
    changed.then_some(split)
}

/// A store in place of a joined one: how far past the joined one's address it writes, and
/// its width.
type Part = (u64, u8);

/// The stores of `new` that take the place of narrower ones of `old`, by position, with
/// those as parts; none unless the two then make as many observable statements.
fn joined(old: &Block, new: &Block, pointer_bits: u32) -> Vec<(usize, Vec<Part>)> {
    let positions = |block: &Block| -> Vec<usize> {
        (0..block.stmts.len())
            .filter(|&at| observable(&block.stmts[at]))
            .collect()
    };
    let (originals, rewritten) = (positions(old), positions(new));
    if originals.len() <= rewritten.len() {
        return Vec::new();
    }
    let [old_places, new_places] = [old, new].map(|block| places(block, pointer_bits));
    let mut found = Vec::new();
    let mut next = 0;
    for at in rewritten {
        let mut taken = 1;
        if let StmtKind::Store { width, .. } = &new.stmts[at].kind
            && let Some(place) = new_places.get(&at)
            && let Some(left) = originals.get(next..)
            && let Some(parts) = parts(old, left, &old_places, place, *width, pointer_bits)
        {
            taken = parts.len();
            found.push((at, parts));
        }
        next += taken;
    }
    if next == originals.len() {
        found
    } else {
        Vec::new()
    }
}

/// The first of the statements of `old` at `positions` as parts of the store of `width`
/// bytes at `joined`, when they are narrower stores that write each of its bytes once.
fn parts(
    old: &Block,
    positions: &[usize],
    places: &BTreeMap<usize, Place>,
    joined: &Place,
    width: u8,
    pointer_bits: u32,
) -> Option<Vec<Part>> {
    let mut parts = Vec::new();
    let mut left: BTreeSet<u64> = (0..u64::from(width)).collect();
    for at in positions {
        let StmtKind::Store { width: part, .. } = &old.stmts[*at].kind else {
            return None;
        };
        let place = places.get(at).filter(|place| place.base == joined.base)?;
        let offset = place.offset.wrapping_sub(joined.offset) & mask(pointer_bits);
        if !(0..u64::from(*part)).all(|byte| left.remove(&offset.wrapping_add(byte))) {
            return None;
        }
        parts.push((offset, *part));
        if left.is_empty() {
            break;
        }
    }
    (parts.len() > 1 && left.is_empty()).then_some(parts)
}

/// An address as an expression and a constant past it.
#[derive(Clone)]
struct Place {
    base: Expr,
    offset: u64,
}

/// Where each store of `block` writes, by position, through the registers that hold a
/// place, but where only memory says it.
fn places(block: &Block, pointer_bits: u32) -> BTreeMap<usize, Place> {
    let mut found = BTreeMap::new();
    let mut held: BTreeMap<u16, Place> = BTreeMap::new();
    for (at, stmt) in block.stmts.iter().enumerate() {
        let mut assigned = None;
        match &stmt.kind {
            StmtKind::Store { addr, .. } => {
                if let Some(place) = place(addr, pointer_bits, &held) {
                    found.insert(at, place);
                }
            }
            StmtKind::Assign { dest, value, .. } if u32::from(dest.width) >= pointer_bits => {
                assigned = place(value, pointer_bits, &held)
                    .filter(|place| count_register(&place.base, dest.index) == 0)
                    .map(|place| (dest.index, place));
            }
            _ => {}
        }
        for_each_write(stmt, |register| {
            held.retain(|&holder, place| {
                holder != register && count_register(&place.base, register) == 0
            });
        });
        held.extend(assigned);
    }
    found
}

fn place(addr: &Expr, pointer_bits: u32, held: &BTreeMap<u16, Place>) -> Option<Place> {
    let mut expr = addr;
    let mut offset = 0u64;
    while let Expr::Bin { op, lhs, rhs } = expr
        && let Expr::Const(constant) = rhs.as_ref()
    {
        offset = match op {
            BinOp::Add => offset.wrapping_add(*constant),
            BinOp::Sub => offset.wrapping_sub(*constant),
            BinOp::And if *constant == mask(pointer_bits) => offset,
            _ => break,
        };
        expr = lhs;
    }
    if let Expr::Reg { index, width } = expr
        && u32::from(*width) >= pointer_bits
        && let Some(place) = held.get(index)
    {
        return Some(Place {
            base: place.base.clone(),
            offset: place.offset.wrapping_add(offset),
        });
    }
    (!reads_memory(expr)).then(|| Place {
        base: expr.clone(),
        offset,
    })
}

/// The store `stmt` as one of each of `parts`, with its address and value, which may read
/// what it writes, first put in the registers `fresh` and the one after it.
fn apart(stmt: &Stmt, parts: &[Part], big_endian: bool, fresh: u16) -> Option<Vec<Stmt>> {
    let Stmt {
        at,
        kind: StmtKind::Store { addr, value, width },
    } = stmt
    else {
        return None;
    };
    let held = [fresh, fresh.checked_add(1)?];
    let mut stmts: Vec<Stmt> = held
        .into_iter()
        .zip([addr, value])
        .map(|(index, value)| Stmt {
            at: *at,
            kind: StmtKind::Assign {
                dest: RegRef { index, width: 64 },
                value: value.clone(),
            },
        })
        .collect();
    let [addr, value] = held.map(|index| Expr::reg(index, 64));
    stmts.extend(parts.iter().map(|&(offset, part)| {
        let below = if big_endian {
            u64::from(width - part) - offset
        } else {
            offset
        };
        Stmt {
            at: *at,
            kind: StmtKind::Store {
                addr: Expr::bin(BinOp::Add, addr.clone(), Expr::constant(offset)),
                value: Expr::bin(BinOp::Shr, value.clone(), Expr::constant(8 * below)),
                width: part,
            },
        }
    }));
    Some(stmts)
}
