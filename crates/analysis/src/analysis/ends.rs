//! The address right after an object, as the distance from the object.

use vlk_ir::ir::visit::children_mut;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind};
use vlk_loader::loader::Image;

/// Writes each address where one object ends and nothing else begins by the object: a loop
/// over an array stops there. What is read there belongs to something else.
pub(super) fn name(ir: &mut FunctionIr, image: &Image) -> bool {
    let mut found = false;
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Store { addr, value, .. } = &mut stmt.kind {
            within(addr, true, image, &mut found);
            within(value, false, image, &mut found);
            continue;
        }
        for operand in stmt.operands_mut() {
            within(operand, false, image, &mut found);
        }
    }
    found
}

fn within(expr: &mut Expr, accessed: bool, image: &Image, found: &mut bool) {
    if !accessed
        && expr.is_address()
        && let Some(end) = expr.place()
        && let Some(start) = ended(image, end)
    {
        *expr = Expr::Bin {
            op: BinOp::Add,
            width: 64,
            lhs: Box::new(Expr::address(start)),
            rhs: Box::new(Expr::number(end - start)),
        };
        *found = true;
        return;
    }
    let accessed = matches!(expr, Expr::Load { .. });
    for child in children_mut(expr) {
        within(child, accessed, image, found);
    }
}

/// Where the object starts that ends at `end`, if nothing begins there.
fn ended(image: &Image, end: u64) -> Option<u64> {
    if image.data_symbols.contains_key(&end)
        || image.functions.contains_key(&end)
        || image
            .section_at(end)
            .is_some_and(|section| !matches!(section.name.as_str(), ".eh_frame" | "__eh_frame"))
    {
        return None;
    }
    let (&start, _) = image.data_symbols.range(..end).next_back()?;
    let ends = match image.data_sizes.get(&start) {
        Some(size) => start.saturating_add(*size),
        // Its section ends with the last object in it.
        None => {
            let section = image.section_at(start)?;
            section.vaddr.saturating_add(section.size)
        }
    };
    (ends == end).then_some(start)
}

#[cfg(test)]
mod tests;
