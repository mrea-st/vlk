use vlk_ir::ir::{Expr, FunctionIr};
use vlk_loader::loader::Image;

/// Loads whose value is the same on every run. Printed as a reference instead, such a
/// value would need a definition only the binary holds.
pub fn fold_constant_data(ir: &mut FunctionIr, image: &Image) {
    fn fold(expr: &mut Expr, image: &Image) {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            fold(child, image);
        }
        if let Expr::Load {
            addr,
            width,
            signed,
        } = expr
            && let Some(value) = fixed_load(image, addr, *width, *signed)
        {
            *expr = value;
        }
    }
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            fold(operand, image);
        }
    }
}

/// What a load gives on every run, if that is known: read-only data, and the entries of
/// the global offset table that never change.
pub(crate) fn fixed_load(image: &Image, addr: &Expr, width: u8, signed: bool) -> Option<Expr> {
    let Expr::Const(address, _) = addr else {
        return None;
    };
    let value = constant(image, *address, width)
        .map(|value| crate::lift::origins::word(image, *address, value))
        .or_else(|| {
            (width == vlk_arch::arch::pointer_bytes(image.isa))
                .then(|| table_entry(image, *address))
                .flatten()
        })?;
    Some(if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width,
        }
    } else {
        value
    })
}

/// The fixed entry of the global offset table at `address`: the address of an
/// object, or the offset of a thread-local one.
fn table_entry(image: &Image, address: u64) -> Option<Expr> {
    let value = image.fixed_table_entry(address)?;
    Some(
        if image.local_entry(address) || image.section_at(value).is_some() {
            Expr::address(value)
        } else {
            Expr::number(value)
        },
    )
}

/// The value at `address` that is the same on every run: constant data outside the import
/// slots, or a word of the code that no dynamic relocation writes.
pub(crate) fn constant(image: &Image, address: u64, width: u8) -> Option<u64> {
    if !matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    let Some(end) = address.checked_add(u64::from(width)) else {
        return None;
    };
    let within = |sections: &[std::ops::Range<u64>]| {
        sections
            .iter()
            .any(|section| section.start <= address && end <= section.end)
    };
    let slot = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    let written = address.saturating_sub(slot - 1)..end;
    let fixed = within(&image.constant_sections)
        && image.imports.range(written.clone()).next().is_none()
        || within(&image.literal_sections)
            && image.literal_relocations.range(written).next().is_none();
    if !fixed {
        return None;
    }
    let Some(bytes) = image.read_vaddr(address, u64::from(width)) else {
        return None;
    };
    Some(image.value(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Stmt, StmtKind};
    use vlk_loader::loader::Section;

    const DATA: u64 = 0x2000;

    fn data_image() -> Image {
        let mut bytes = vec![0xc3; 16];
        bytes.extend([0x65, 0x1e, 0x5c, 0xe8, 0x11, 0x22, 0x33, 0x44]);
        bytes.extend([0xff; 8]);
        let mut image = Image::from_code(Isa::X86_64, 0x1000, bytes);
        image.sections[0].size = 16;
        image.sections[0].file_size = 16;
        image.sections.push(Section {
            name: ".rodata".to_owned(),
            vaddr: DATA,
            size: 24,
            file_offset: Some(16),
            file_size: 16,
            executable: false,
            loaded: true,
            read_only: true,
        });
        image.constant_sections.push(DATA..DATA + 16);
        image
    }

    fn load(address: u64, width: u8, signed: bool) -> Expr {
        Expr::Load {
            addr: Box::new(Expr::number(address)),
            width,
            signed,
        }
    }

    fn folded(image: &Image, value: Expr) -> Expr {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
        fold_constant_data(&mut ir, image);
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = ir.blocks[0].stmts.pop()
        else {
            panic!("the return stays");
        };
        value
    }

    #[test]
    fn the_word_after_an_import_slot_of_a_32_bit_file_is_constant() {
        let mut image = data_image();
        image.isa = Isa::I386;
        image.imports.insert(DATA, "ext".to_owned());
        assert_eq!(constant(&image, DATA, 4), None);
        assert_eq!(constant(&image, DATA + 2, 4), None);
        assert_eq!(constant(&image, DATA + 4, 4), Some(0x4433_2211));
    }

    #[test]
    fn read_only_data_at_fixed_addresses_becomes_constants() {
        let image = data_image();
        assert_eq!(
            folded(&image, load(DATA, 8, false)),
            Expr::number(0x4433_2211_e85c_1e65)
        );
        assert_eq!(
            folded(&image, load(DATA + 2, 2, true)),
            Expr::SignExtend {
                value: Box::new(Expr::number(0xe85c)),
                width: 2
            }
        );
        let sum = Expr::bin(BinOp::Add, load(DATA + 8, 4, false), Expr::reg(0, 64));
        assert_eq!(
            folded(&image, sum),
            Expr::bin(BinOp::Add, Expr::number(0xffff_ffff), Expr::reg(0, 64))
        );
    }

    #[test]
    fn an_entry_of_the_global_offset_table_is_the_address_it_holds() {
        let mut image = data_image();
        image.constant_sections.clear();
        image.sections[1].name = ".got".to_owned();
        image.bytes[16..24].copy_from_slice(&0x1004u64.to_le_bytes());
        assert_eq!(folded(&image, load(DATA, 8, false)), Expr::address(0x1004));
        assert_eq!(folded(&image, load(DATA, 4, false)), load(DATA, 4, false));
        // The distance of a thread's variable from its block.
        assert_eq!(
            folded(&image, load(DATA + 8, 8, false)),
            Expr::number(u64::MAX)
        );
        image.sections[1].read_only = false;
        assert_eq!(folded(&image, load(DATA, 8, false)), load(DATA, 8, false));
    }

    #[test]
    fn other_memory_keeps_its_loads() {
        let image = data_image();
        for kept in [
            load(DATA + 12, 8, false),
            load(DATA + 16, 4, false),
            load(0x1000, 4, false),
            Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::number(DATA), Expr::reg(0, 64))),
                width: 4,
                signed: false,
            },
            load(DATA, 16, false),
            load(0x9000, 4, false),
        ] {
            assert_eq!(folded(&image, kept.clone()), kept);
        }
        let mut written = data_image();
        written.constant_sections.clear();
        assert_eq!(folded(&written, load(DATA, 4, false)), load(DATA, 4, false));
        let mut imported = data_image();
        imported.imports.insert(DATA + 4, "import".to_owned());
        assert_eq!(
            folded(&imported, load(DATA, 8, false)),
            load(DATA, 8, false)
        );
        assert_eq!(
            folded(&imported, load(DATA + 8, 4, false)),
            load(DATA + 8, 4, false)
        );
        assert_eq!(
            folded(&imported, load(DATA, 2, false)),
            Expr::number(0x1e65)
        );
    }
}
