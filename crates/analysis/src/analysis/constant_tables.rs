//! Read-only data a function reads at an address it computes, such as the table a
//! `switch` over values is compiled to, as far as that address is known to reach.

use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

use vlk_ir::ir::visit::statement_loads;
use vlk_ir::ir::{ConstantTable, Expr, FunctionIr, Stmt};
use vlk_loader::loader::Image;

use crate::ssa::ranges::Ranges;

/// A table of more bytes is left to its declaration.
const LIMIT: u64 = 4096;
const GUARD_DEPTH: usize = 2;

struct Found<'a> {
    image: &'a Image,
    /// Elements read from each address at each width.
    elements: BTreeMap<(u64, u8), u64>,
    /// Addresses used some way that does not bound what is read from them.
    unbounded: FxHashSet<u64>,
}

impl Found<'_> {
    fn walk(&mut self, expr: &Expr, ranges: &Ranges, block: usize) {
        let Expr::Load { addr, width, .. } = expr else {
            if let Expr::Const(value, _) = expr
                && constant(self.image, *value)
            {
                self.unbounded.insert(*value);
            }
            for child in vlk_ir::ir::visit::children(expr) {
                self.walk(child, ranges, block);
            }
            return;
        };
        let mut base = None;
        for (term, negative) in terms(addr, self.image) {
            match term {
                Expr::Const(value, _)
                    if !negative && base.is_none() && constant(self.image, *value) =>
                {
                    base = Some(*value);
                }
                _ => self.walk(term, ranges, block),
            }
        }
        let Some(base) = base else {
            return;
        };
        if self.reach(addr, base, *width, ranges, block).is_none() {
            self.unbounded.insert(base);
        }
    }

    /// Records the elements a load of `width` bytes at `addr` may read from `base` on.
    fn reach(
        &mut self,
        addr: &Expr,
        base: u64,
        width: u8,
        ranges: &Ranges,
        block: usize,
    ) -> Option<()> {
        let fact = ranges.eval(addr, block, GUARD_DEPTH)?;
        let step = u64::from(width);
        let low = step - 1;
        // Every address is a whole number of elements past the base.
        if !step.is_power_of_two()
            || (fact.zeros | fact.ones) & low != low
            || fact.ones & low != base & low
            || fact.lo < base
        {
            return None;
        }
        let bytes = (fact.hi - base).checked_add(step)?;
        if bytes > LIMIT {
            return None;
        }
        let elements = bytes / step;
        let known = self.elements.entry((base, width)).or_default();
        *known = (*known).max(elements);
        Some(())
    }
}

fn constant(image: &Image, address: u64) -> bool {
    let mut sections = image.constant_sections.iter();
    sections.any(|section| section.contains(&address))
}

/// The terms of the address a load reads at.
fn terms<'e>(addr: &'e Expr, image: &Image) -> Vec<(&'e Expr, bool)> {
    let sum = if vlk_arch::arch::pointer_bytes(image.isa) == 4 {
        vlk_ir::ir::visit::low_word(addr)
    } else {
        addr
    };
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(sum, false, &mut terms);
    terms
}

/// Whether `stmt` loads from an address counted from one in a constant section.
fn reads_table(stmt: &Stmt, image: &Image) -> bool {
    statement_loads(stmt).into_iter().any(|(addr, _)| {
        let mut terms = terms(addr, image).into_iter();
        terms.any(|(term, negative)| {
            matches!(term, Expr::Const(value, _) if !negative && constant(image, *value))
        })
    })
}

pub(super) fn constant_tables(ir: &FunctionIr, image: &Image) -> Vec<ConstantTable> {
    if image.constant_sections.is_empty() {
        return Vec::new();
    }
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| reads_table(stmt, image)) {
        return Vec::new();
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return Vec::new();
    };
    let ranges = Ranges::solve(&ssa);
    let mut found = Found {
        image,
        elements: BTreeMap::new(),
        unbounded: FxHashSet::default(),
    };
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        if !ranges.executable(block) {
            continue;
        }
        for stmt in &body.stmts {
            for value in stmt.operands() {
                found.walk(value, &ranges, block);
            }
        }
    }
    let Found {
        elements,
        unbounded,
        ..
    } = found;
    elements
        .into_iter()
        .filter(|((address, _), _)| !unbounded.contains(address))
        .filter_map(|((address, width), count)| {
            let values = (0..count)
                .map(|index| {
                    crate::lift::constant_data::constant(
                        image,
                        address + index * u64::from(width),
                        width,
                    )
                })
                .collect::<Option<Vec<_>>>()?;
            Some(ConstantTable {
                address,
                width,
                values,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Block, Cond};
    use vlk_loader::loader::Section;

    const DATA: u64 = 0x2000;

    fn image() -> Image {
        let mut bytes = vec![0xc3; 16];
        bytes.extend(1..=16);
        let mut image = Image::from_code(Isa::X86_64, 0x1000, bytes);
        image.sections[0].size = 16;
        image.sections[0].file_size = 16;
        image.sections.push(Section {
            name: ".rodata".to_owned(),
            vaddr: DATA,
            size: 16,
            file_offset: Some(16),
            file_size: 16,
            executable: false,
            loaded: true,
            read_only: true,
        });
        image.constant_sections.push(DATA..DATA + 16);
        image
    }

    fn index() -> Expr {
        Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(0xffff_ffff))
    }

    fn load(addr: Expr, width: u8) -> Expr {
        Expr::load(addr, width)
    }

    /// `if (index > last) return 0; return value;`
    fn guarded(last: u64, value: Expr) -> FunctionIr {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        let blocks = [
            vec![Stmt::brif(Cond::Hi, index(), Expr::number(last), 0x20)],
            vec![Stmt::ret(value)],
            vec![Stmt::ret(Expr::number(0))],
        ];
        ir.code.blocks = blocks
            .into_iter()
            .enumerate()
            .map(|(index, stmts)| Block {
                start: 0x10 * index as u64,
                stmts,
            })
            .collect();
        ir
    }

    fn at(offset: Expr) -> Expr {
        Expr::bin(BinOp::Add, Expr::number(DATA), offset)
    }

    #[test]
    fn a_table_reaches_as_far_as_its_index_is_bounded() {
        let image = image();
        let bytes = guarded(6, load(at(index()), 1));
        assert_eq!(
            constant_tables(&bytes, &image),
            [ConstantTable {
                address: DATA,
                width: 1,
                values: vec![1, 2, 3, 4, 5, 6, 7],
            }]
        );
        let scaled = Expr::bin(BinOp::Shl, index(), Expr::number(2));
        let words = guarded(2, load(at(scaled), 4));
        assert_eq!(
            constant_tables(&words, &image),
            [ConstantTable {
                address: DATA,
                width: 4,
                values: vec![0x0403_0201, 0x0807_0605, 0x0c0b_0a09],
            }]
        );
    }

    #[test]
    fn an_address_kept_to_32_bits_reaches_the_table_it_reaches_without_the_mask() {
        let mut image = image();
        image.isa = Isa::I386;
        let address = Expr::bin(BinOp::And, at(index()), Expr::number(0xffff_ffff));
        let [table] = &constant_tables(&guarded(6, load(address, 1)), &image)[..] else {
            panic!("one table");
        };
        assert_eq!((table.address, table.values.len()), (DATA, 7));
    }

    #[test]
    fn a_table_without_a_known_end_is_not_recorded() {
        let image = image();
        let unguarded =
            FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(load(at(index()), 1))]);
        let past_the_section = guarded(16, load(at(index()), 1));
        let unaligned = guarded(2, load(at(index()), 4));
        let address_kept = guarded(
            6,
            Expr::bin(BinOp::Add, load(at(index()), 1), Expr::number(DATA)),
        );
        let read_twice = guarded(
            6,
            Expr::bin(
                BinOp::Add,
                load(at(index()), 1),
                load(at(Expr::reg(6, 64)), 1),
            ),
        );
        for (name, ir) in [
            ("unguarded", unguarded),
            ("past the section", past_the_section),
            ("unaligned", unaligned),
            ("address kept", address_kept),
            ("read twice", read_twice),
        ] {
            assert_eq!(constant_tables(&ir, &image), [], "{name}");
        }
        let mut written = self::image();
        written.constant_sections.clear();
        let bytes = guarded(6, load(at(index()), 1));
        assert_eq!(constant_tables(&bytes, &written), []);
    }
}
