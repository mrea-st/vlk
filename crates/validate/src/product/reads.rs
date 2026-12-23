//! How often each side reads memory outside its frame. The comparison takes such memory to
//! change by the function's own stores and calls alone, so that two reads give one value.
//! Where it is volatile or another thread writes it, the second may give a value that the
//! original never saw.

use std::collections::BTreeSet;

use rustc_hash::FxHashMap;
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind, visit};

use super::dead_stores::Frame;
use super::{Application, Verdict};

/// The refutation where a path of the rewritten side reads such memory more often. A load may
/// be split, joined with its neighbours or moved to another block, as long as no path has more
/// of them. One that is gone is left to [`super::Assumption::PlainLoads`]: the values that
/// remain are ones the original saw.
pub(super) fn more(application: &Application) -> Option<Verdict> {
    let frames = [Frame::of(application, 0), Frame::of(application, 1)];
    let sides = [&application.before, &application.after];
    let added: Vec<i64> = (0..application.before.len())
        .map(|block| {
            let [old, new] =
                [0, 1].map(|side| outside(application, sides[side], frames[side].as_ref(), block));
            let count = if new.len() > old.len() {
                spans(&new).max(old.len())
            } else {
                new.len()
            };
            count as i64 - old.len() as i64
        })
        .collect();
    if added.iter().all(|&added| added <= 0) {
        return None;
    }
    let more = |block: usize| {
        let refuted = Verdict::NotProved {
            what: format!(
                "block {:#x}: the rewritten side reads memory outside the frame more often",
                application.before[block].start
            ),
            state: "whatever the registers and memory hold".to_owned(),
        };
        // Only where no other address reaches either frame does each lie outside it.
        let apart = |frame: &Option<Frame>| frame.as_ref().is_some_and(|frame| !frame.escaped);
        if frames.iter().all(apart) {
            refuted
        } else {
            refuted.unsure("a load added may be from the frame")
        }
    };
    let successors =
        vlk_ir::ir::cfg::Cfg::open(&application.before, &application.landing_pads).successors;
    // The most reads added on a path to where each block starts. A path without a loop has at
    // most every block, so what still grows after as many passes grows on a loop.
    let mut most: Vec<Option<i64>> = vec![None; added.len()];
    *most.first_mut()? = Some(0);
    for pass in 0..=added.len() {
        let mut grown = None;
        for (block, added) in added.iter().enumerate() {
            let Some(leaving) = most[block].map(|most| most + added) else {
                continue;
            };
            for &next in &successors[block] {
                if most[next].is_none_or(|most| most < leaving) {
                    most[next] = Some(leaving);
                    grown = Some(next);
                }
            }
        }
        match grown {
            None => break,
            Some(block) if pass == added.len() => return Some(more(block)),
            Some(_) => {}
        }
    }
    (0..added.len())
        .find(|&block| {
            successors[block].is_empty() && most[block].is_some_and(|most| most + added[block] > 0)
        })
        .map(more)
}

/// The address and width of each load of a block that is neither from the frame nor from the
/// binary's constant data, on the path through its selects that has the most.
fn outside<'a>(
    application: &Application,
    blocks: &'a [Block],
    frame: Option<&Frame>,
    block: usize,
) -> Vec<(&'a Expr, u8)> {
    let constant = |addr: &Expr, width: u8| {
        matches!(addr, Expr::Const(address, _) if (0..u64::from(width))
            .all(|byte| application.constant_reads.contains_key(&address.wrapping_add(byte))))
    };
    let mut kept = Vec::new();
    let mut fields = Fields {
        all: &application.list_fields,
        read: BTreeSet::new(),
    };
    for (number, stmt) in blocks[block].stmts.iter().enumerate() {
        let counted = |addr: &Expr, width: u8| {
            !constant(addr, width)
                && frame.is_none_or(|frame| frame.slot(addr, (block, number)).is_none())
        };
        for operand in stmt.operands() {
            let back = match &stmt.kind {
                StmtKind::Store { addr, value, width } if std::ptr::eq(operand, value) => {
                    Some((addr, *width))
                }
                _ => None,
            };
            loads(operand, back, &counted, &mut fields, &mut kept);
        }
        fields.pass(stmt);
    }
    kept
}

/// The fields of argument lists `va_arg` reads. The statements it stands for name a field
/// again wherever they need its value, where the code reads it once.
struct Fields<'a> {
    all: &'a [(Expr, u8)],
    /// Which of them were read or written on the way, with no call since.
    read: BTreeSet<usize>,
}

impl Fields<'_> {
    /// Whether the load is one of a field whose value is known.
    fn known(&mut self, addr: &Expr, width: u8) -> bool {
        let field = self
            .all
            .iter()
            .position(|(at, of)| at == addr && *of == width);
        field.is_some_and(|field| !self.read.insert(field))
    }

    fn pass(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Assign { dest, .. } => self
                .read
                .retain(|&field| !visit::reads_register(&self.all[field].0, dest.index)),
            StmtKind::Store { addr, width, .. } => {
                self.known(addr, *width);
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } => self.read.clear(),
            _ => {}
        }
    }
}

/// Adds the loads of `expr` that are `counted`. One that is the whole value stored `back` where it was read
/// stands for a store not made.
fn loads<'a>(
    expr: &'a Expr,
    back: Option<(&Expr, u8)>,
    counted: &dyn Fn(&Expr, u8) -> bool,
    fields: &mut Fields,
    found: &mut Vec<(&'a Expr, u8)>,
) {
    match expr {
        Expr::Load { addr, width, .. }
            if back.is_some_and(|(at, of)| *at == **addr && of == *width) => {}
        Expr::Load { addr, width, .. } => {
            loads(addr, None, counted, fields, found);
            if !fields.known(addr, *width) && counted(addr, *width) {
                found.push((addr, *width));
            }
        }
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            loads(lhs, None, counted, fields, found);
            loads(rhs, None, counted, fields, found);
            let before = fields.read.clone();
            let mut arms = [Vec::new(), Vec::new()];
            loads(then, back, counted, fields, &mut arms[0]);
            let read = std::mem::replace(&mut fields.read, before);
            loads(els, back, counted, fields, &mut arms[1]);
            // The next select on the same comparison takes the same arm, which has read
            // what that arm needs again.
            fields.read.extend(read);
            let [then, els] = arms;
            found.extend(if then.len() > els.len() { then } else { els });
        }
        _ => {
            for child in visit::children(expr) {
                loads(child, None, counted, fields, found);
            }
        }
    }
}

/// How many loads these are where one that starts at the byte another ends at counts with it,
/// as the parts of a wider load that was split do.
fn spans(loads: &[(&Expr, u8)]) -> usize {
    let mut placed: Vec<(&Expr, i64, u8)> = loads
        .iter()
        .map(|&(addr, width)| {
            let (base, offset) = vlk_ir::ir::memory::split_offset(addr);
            (base, offset, width)
        })
        .collect();
    placed.sort_by_key(|&(_, offset, _)| offset);
    // How many spans of a base end at each byte.
    let mut ends: FxHashMap<(&Expr, i64), usize> = FxHashMap::default();
    let mut count = 0;
    for (base, offset, width) in placed {
        match ends.get_mut(&(base, offset)).filter(|open| **open > 0) {
            Some(open) => *open -= 1,
            None => count += 1,
        }
        *ends.entry((base, offset + i64::from(width))).or_default() += 1;
    }
    count
}
