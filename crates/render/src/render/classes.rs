use rustc_hash::FxHashSet;
use std::fmt::Write;

use vlk_ir::ir::{Expr, FunctionIr, StmtKind};
use vlk_loader::loader::Image;

use super::Symbols;

pub(super) fn name_tables(image: &Image, symbols: &mut Symbols) {
    let mut reserved: FxHashSet<_> = symbols
        .data
        .values()
        .map(|name| vlk_types::types::sanitize(name))
        .collect();
    reserved.extend(symbols.functions.values().cloned());
    for class in image.classes() {
        for table in &class.vtables {
            if symbols.data.contains_key(&table.address) {
                continue;
            }
            let name = super::vacant_name(
                &super::globals::identifier(&format!("{}_vtable_{}", class.name, table.offset)),
                &mut reserved,
            );
            symbols.data.insert(table.address, name);
        }
    }
}

pub fn comments(ir: &FunctionIr, image: &Image) -> String {
    let mut output = String::new();
    let mut seen = FxHashSet::default();
    for statement in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Store {
            value: Expr::Const(address, _),
            width,
            ..
        } = &statement.kind
        else {
            continue;
        };
        if *width != vlk_arch::arch::pointer_bytes(image.isa) {
            continue;
        }
        if !seen.insert(*address) {
            continue;
        }
        for class in image.classes() {
            if class.vtables.iter().any(|table| table.address == *address) {
                let name = vlk_base::text::in_comment(&class.name);
                let _ = writeln!(
                    output,
                    "/* C++ object initialization or destruction: {name} vtable at {address:#x}. */"
                );
            }
        }
    }
    output
}
