//! Addresses one past an object of the frame. The next object may start there, so what such
//! an address belongs to is told by what it is used with: a pointer into the object it is
//! compared with, the list that reads the registers saved below it, or the accesses below
//! it from a pointer that starts there and only moves down.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::frame::{Frame, frame_slot};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind, visit};

use super::Layout;
use super::indexed::descending;
use super::kept::Kept;

/// The end of an object, as addresses at one height of the stack pointer write it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct End {
    /// Where the object starts, past the stack pointer's value on entry.
    pub slot: i64,
    /// The same past the stack pointer where the address is used.
    pub start: i64,
    pub size: i64,
}

impl End {
    /// The size of the object added to where it starts, which keeps the address apart from
    /// that of the next object.
    fn address(self, sp: RegisterIndex) -> Expr {
        let start = Expr::bin(
            BinOp::Add,
            Expr::reg(sp, 64),
            Expr::number(self.start as u64),
        );
        Expr::bin(BinOp::Add, start, Expr::number(self.size as u64))
    }
}

/// The start past the stack pointer and the size in an address that is written as the end
/// of an object.
#[must_use]
pub fn end_parts(address: &Expr, sp: RegisterIndex) -> Option<(i64, i64)> {
    let sum = |expr: &Expr| match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(by, _) => Some((lhs.as_ref().clone(), *by as i64)),
            _ => None,
        },
        _ => None,
    };
    let (start, size) = sum(address)?;
    let (base, start) = sum(&start)?;
    (base == Expr::reg(sp, 64)).then_some((start, size))
}

/// The two sides of an equality or a difference taken in `expr`.
fn sides(expr: &mut Expr) -> Option<[&mut Expr; 2]> {
    match expr {
        Expr::Bin {
            op: BinOp::Xor | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => Some([lhs, rhs]),
        Expr::Select(select) => Some([&mut select.lhs, &mut select.rhs]),
        _ => None,
    }
}

/// Whether `is` holds for a side of a comparison in `stmt`.
pub fn compares(stmt: &Stmt, is: &impl Fn(&Expr) -> bool) -> bool {
    fn within(expr: &Expr, is: &impl Fn(&Expr) -> bool) -> bool {
        let compared = match expr {
            Expr::Bin {
                op: BinOp::Xor | BinOp::Sub,
                lhs,
                rhs,
                ..
            } => is(lhs) || is(rhs),
            Expr::Select(select) => is(&select.lhs) || is(&select.rhs),
            _ => false,
        };
        compared
            || visit::children(expr)
                .into_iter()
                .any(|child| within(child, is))
    }
    matches!(&stmt.kind, StmtKind::Brif { lhs, rhs, .. } if is(lhs) || is(rhs))
        || stmt
            .operands()
            .into_iter()
            .any(|operand| within(operand, is))
}

/// Calls `see` with the two sides of each comparison in `stmt`.
fn comparisons(stmt: &mut Stmt, see: &mut impl FnMut(&mut Expr, &mut Expr)) {
    fn within(expr: &mut Expr, see: &mut impl FnMut(&mut Expr, &mut Expr)) {
        if let Some([lhs, rhs]) = sides(expr) {
            see(lhs, rhs);
        }
        for child in visit::children_mut(expr) {
            within(child, see);
        }
    }
    if let StmtKind::Brif { lhs, rhs, .. } = &mut stmt.kind {
        see(lhs, rhs);
    }
    for operand in stmt.operands_mut() {
        within(operand, see);
    }
}

/// `address` without the mask that keeps the bits of a 32-bit one.
fn unmasked(address: &mut Expr, narrow: bool) -> &mut Expr {
    let masked = narrow
        && matches!(address, Expr::Bin { op: BinOp::And, rhs, .. }
            if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)));
    if !masked {
        return address;
    }
    match address {
        Expr::Bin { lhs, .. } => lhs,
        _ => unreachable!("a mask is a binary operation"),
    }
}

/// A variable whose value is the end of an object where it is compared.
struct Holder {
    object: (i64, i64),
    reads: usize,
}

/// Writes each address in `ir` that stands for the end of an object as such, and returns
/// them. `frame` is what is known of the frame of `ir`, `saves` where a variadic function
/// saves registers.
pub fn write_ends(
    ir: &mut FunctionIr,
    frame: &Frame,
    layout: &Layout,
    saves: &[(i64, i64)],
) -> Vec<End> {
    crate::observer::checked("passes::frame_objects::write_ends", ir, |ir| {
        written(ir, frame, layout, saves)
    })
}

fn written(ir: &mut FunctionIr, frame: &Frame, layout: &Layout, saves: &[(i64, i64)]) -> Vec<End> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let objects: Vec<(i64, i64)> = layout
        .placement()
        .objects
        .into_iter()
        .map(|(start, size)| (start, start.saturating_add(size as i64)))
        .collect();
    if objects.is_empty() {
        return Vec::new();
    }
    let mut assigned: FxHashMap<RegisterIndex, Vec<_>> = FxHashMap::default();
    let mut uses_end = false;
    frame.visit(&ir.code.blocks, |state, at, stmt| {
        let framed = |expr: &Expr| state.stack(expr).is_some();
        uses_end |= compares(stmt, &framed)
            || matches!(&stmt.kind, StmtKind::Store { value, .. } if !saves.is_empty() && framed(value));
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && let Some(end) = state.stack(value)
        {
            assigned
                .entry(dest.index)
                .or_default()
                .push((at, end, state.displacement()));
        }
    });
    if !uses_end && assigned.is_empty() {
        return Vec::new();
    }
    let mut kept = Kept::of(ir, frame);
    let registers = if uses_end { kept.solve() } else { Vec::new() };
    // The one object all the addresses a pointer may come from are in.
    let object = |held: super::kept::Held| {
        let mut found = held.keys().map(|at| {
            objects
                .iter()
                .find(|(start, end)| (*start..*end).contains(at))
                .copied()
        });
        let first = found.next()??;
        found.all(|other| other == Some(first)).then_some(first)
    };
    let mut ends: Vec<End> = Vec::new();
    let mut edits = Vec::new();
    let mut held: FxHashMap<RegisterIndex, Option<Holder>> = FxHashMap::default();
    // `address` written as the end of `(start, end)`, where it is spelled out there.
    let write =
        |address: &mut Expr, (start, end): (i64, i64), height: Option<i64>, ends: &mut Vec<End>| {
            let address = unmasked(address, narrow);
            let Some(height) = height else {
                return false;
            };
            if frame_slot(address, height, sp) != Some(end) {
                return false;
            }
            let known = End {
                slot: start,
                start: start - height,
                size: end - start,
            };
            // At two heights the stack pointer may be as far from two objects.
            let same = |other: &&End| (other.start, other.size) == (known.start, known.size);
            match ends.iter().find(same) {
                Some(other) if other.slot != known.slot => return false,
                Some(_) => {}
                None => ends.push(known),
            }
            *address = known.address(sp);
            true
        };
    kept.walk(&registers, |at, stmt, state, registers| {
        let mut edited = stmt.clone();
        let mut changed = false;
        let mut use_as_end = |address: &mut Expr, (start, end): (i64, i64)| {
            if state.stack(address) != Some(end) {
                return;
            }
            if write(address, (start, end), state.displacement(), &mut ends) {
                changed = true;
            } else if let Expr::Reg { index, .. } = unmasked(address, narrow) {
                let known = held.entry(*index).or_insert(Some(Holder {
                    object: (start, end),
                    reads: 0,
                }));
                match known {
                    Some(known) if known.object == (start, end) => known.reads += 1,
                    _ => *known = None,
                }
            }
        };
        comparisons(&mut edited, &mut |lhs, rhs| {
            let left = object(kept.held(lhs, state, registers));
            let right = object(kept.held(rhs, state, registers));
            if let Some(object) = left {
                use_as_end(rhs, object);
            }
            if let Some(object) = right {
                use_as_end(lhs, object);
            }
        });
        if let StmtKind::Store { value, .. } = &mut edited.kind
            && let Some(end) = state
                .stack(value)
                .filter(|end| saves.iter().any(|(_, saved)| saved == end))
            && let Some(object) = objects.iter().find(|(_, other)| *other == end)
        {
            use_as_end(value, *object);
        }
        if changed {
            edits.push((at, edited));
        }
    });
    // A variable that is read only as the end of one object holds that end.
    let reads = |register: RegisterIndex| {
        let mut reads = 0;
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            visit::for_each_read(stmt, |read| reads += usize::from(read == register));
        }
        reads
    };
    let writes = |register: RegisterIndex| {
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let writes = stmts.filter(|stmt| visit::statement_writes_register(stmt, register));
        let mut params = ir.declaration.params.iter();
        writes.count() + usize::from(params.any(|param| param.index == register))
    };
    for (register, held) in held {
        let (Some(held), Some(assigned)) = (held, assigned.get(&register)) else {
            continue;
        };
        if register == sp
            || assigned.iter().any(|(_, end, _)| *end != held.object.1)
            || reads(register) != held.reads
            || writes(register) != assigned.len()
        {
            continue;
        }
        for (at, _, height) in assigned {
            let mut stmt = ir.code.blocks[at.block].stmts[at.position].clone();
            if let StmtKind::Assign { value, .. } = &mut stmt.kind
                && write(value, held.object, *height, &mut ends)
            {
                edits.push((*at, stmt));
            }
        }
    }
    for (register, end) in descending(ir, sp, &layout.frames) {
        let Some(object) = objects.iter().find(|(_, other)| *other == end) else {
            continue;
        };
        for (at, _, height) in assigned.get(&register).into_iter().flatten() {
            let mut stmt = ir.code.blocks[at.block].stmts[at.position].clone();
            if let StmtKind::Assign { value, .. } = &mut stmt.kind
                && write(value, *object, *height, &mut ends)
            {
                edits.push((*at, stmt));
            }
        }
    }
    for (at, stmt) in edits {
        ir.code.blocks[at.block].stmts[at.position] = stmt;
    }
    ends
}
