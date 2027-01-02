//! The addresses among the constants whose origin the code does not tell, by the index
//! added to them or by how the code has to hold them.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::dead_code::is_scaled;
use vlk_base::target::Isa;
use vlk_ir::ir::visit::{address_terms, children_mut};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Origin, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// Takes the constant that only multiples are added to for the address of a table: in the
/// address of an access where the image has anything there, and elsewhere where a datum
/// starts there.
pub(super) fn mark(ir: &mut FunctionIr, image: &Image) {
    if image.relocated.complete {
        return;
    }
    if ir.isa == Isa::Arm32 {
        let statements = ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts);
        for operand in statements.flat_map(Stmt::operands_mut) {
            mark_data(operand, image);
        }
    }
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    let mut assigned: FxHashMap<RegisterIndex, Expr> = FxHashMap::default();
    let mut several = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            if assigned.contains_key(&register) {
                several.insert(register);
            }
            let value = match &stmt.kind {
                StmtKind::Assign { value, .. } => value.clone(),
                _ => Expr::reg(register, 64),
            };
            assigned.insert(register, value);
        }
    }
    assigned.retain(|register, value| {
        !several.contains(register)
            && !matches!(value, Expr::Reg { index, .. } if index == register)
    });
    let marker = Marker {
        image,
        assigned,
        pointer,
    };
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Stmt {
            kind: StmtKind::Store { addr, value, .. },
            ..
        } = stmt
        {
            marker.visit(addr, true);
            marker.visit(value, false);
            continue;
        }
        for operand in stmt.operands_mut() {
            marker.visit(operand, false);
        }
    }
}

/// Takes for an address each constant that lies in data and that no one ARM instruction holds,
/// so that the code loads it or forms it of two halves: such a number is hardly any other.
fn mark_data(expr: &mut Expr, image: &Image) {
    let held = |value: u32| {
        let halves = (value >> 16, value & 0xffff);
        halves.0 == 0 || halves.0 == halves.1 || (0..32).any(|by| value.rotate_left(by) < 0x100)
    };
    if let Expr::Const(value, origin @ Origin::Unknown) = expr
        && u32::try_from(*value).is_ok_and(|value| !held(value))
        && (image.section_at(*value)).is_some_and(|section| !section.executable)
    {
        *origin = Origin::Address;
    }
    // The operand of any other operation is a mask or a factor.
    let places = match expr {
        Expr::Bin { op, .. } => matches!(op, BinOp::Add | BinOp::Sub),
        _ => true,
    };
    for child in children_mut(expr) {
        if places || !matches!(child, Expr::Const(..)) {
            mark_data(child, image);
        }
    }
}

struct Marker<'a> {
    image: &'a Image,
    /// The value of each register that is written once.
    assigned: FxHashMap<RegisterIndex, Expr>,
    pointer: u8,
}

impl Marker<'_> {
    fn visit(&self, expr: &mut Expr, accessed: bool) {
        if self.counts_from_table(expr, accessed) {
            mark_constant(expr);
        }
        let accessed = matches!(expr, Expr::Load { .. });
        for child in children_mut(expr) {
            self.visit(child, accessed);
        }
    }

    fn counts_from_table(&self, expr: &Expr, accessed: bool) -> bool {
        let mut terms = Vec::new();
        address_terms(expr, false, self.pointer, &mut terms);
        let mut place = None;
        for (term, negative) in &terms {
            match term {
                Expr::Const(value @ 1.., Origin::Unknown) if !negative && place.is_none() => {
                    place = Some(*value);
                }
                Expr::Const(..) => return false,
                term if !is_scaled(term, &|register| self.assigned.get(&register)) => return false,
                _ => {}
            }
        }
        terms.len() > 1
            && place.is_some_and(|place| {
                if accessed {
                    self.image.section_at(place).is_some()
                } else {
                    self.image.data_symbols.contains_key(&place)
                }
            })
    }
}

/// Marks the one constant that is a term of the sum `expr`.
fn mark_constant(expr: &mut Expr) {
    match expr {
        Expr::Const(_, origin @ Origin::Unknown) => *origin = Origin::Address,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => {
            mark_constant(lhs);
            mark_constant(rhs);
        }
        // The mask to the width of an address.
        Expr::Bin {
            op: BinOp::And,
            lhs,
            ..
        } => mark_constant(lhs),
        _ => {}
    }
}

#[cfg(test)]
mod tests;
