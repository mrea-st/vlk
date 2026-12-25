//! Places that position-independent i386 code counts from the global offset table.

use vlk_ir::ir::{BinOp, Expr, FunctionIr, visit};
use vlk_loader::loader::Image;

/// Joins the address of the table and the distance from it: `(table + i) + distance` is
/// `place + i`. The table is only where the code counts from. Any other address may be
/// an object's, and a distance from it a place within the object.
pub(super) fn join(ir: &mut FunctionIr, image: &Image) {
    let Some(table) = crate::lift::offset_table(image) else {
        return;
    };
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            join_sum(operand, table);
        }
    }
}

fn join_sum(expr: &mut Expr, table: u64) {
    if let Some(joined) = joined(expr, table) {
        *expr = joined;
    }
    for child in visit::children_mut(expr) {
        join_sum(child, table);
    }
}

fn joined(expr: &Expr, table: u64) -> Option<Expr> {
    let mut terms = Vec::new();
    visit::sum_terms(expr, false, &mut terms);
    let mut place = 0u64;
    let (mut from_table, mut constants) = (false, 0);
    let mut rest = Vec::new();
    for (term, negative) in terms {
        match term {
            Expr::Const(value, _) => {
                from_table |= *value == table && !negative;
                constants += 1;
                place = if negative {
                    place.wrapping_sub(*value)
                } else {
                    place.wrapping_add(*value)
                };
            }
            term => rest.push(term),
        }
    }
    (from_table && constants > 1 && u32::try_from(place).is_ok()).then(|| {
        rest.into_iter().fold(Expr::address(place), |sum, term| {
            Expr::bin(BinOp::Add, sum, term.clone())
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::Stmt;
    use vlk_loader::loader::Section;

    #[test]
    fn only_a_distance_from_the_offset_table_joins_its_address() {
        const TABLE: u64 = 0x4db8;
        let mut image = Image::from_code(Isa::I386, 0x1000, vec![0xc3]);
        let table = Section {
            name: ".got.plt".to_owned(),
            vaddr: TABLE,
            ..image.sections[0].clone()
        };
        image.sections.push(table);
        let sum = |address, distance| {
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::address(address), Expr::reg(1, 64)),
                Expr::number(distance),
            )
        };
        let object = |address| Expr::bin(BinOp::Add, Expr::address(address), Expr::reg(1, 64));
        let below = 0x44d8u64.wrapping_neg();
        for (address, expected) in [
            (sum(TABLE, below), object(0x8e0)),
            (sum(0x5000, 4), sum(0x5000, 4)),
            (object(TABLE), object(TABLE)),
        ] {
            let returned = |address| vec![Stmt::ret(Expr::load(address, 1))];
            let mut ir = FunctionIr::single_block(Isa::I386, returned(address));
            join(&mut ir, &image);
            assert_eq!(ir.code.blocks[0].stmts, returned(expected));
        }
    }
}
