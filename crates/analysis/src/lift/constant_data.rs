use vlk_base::target::Isa;
use vlk_ir::ir::visit::{children, children_mut};
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, Stmt};
use vlk_loader::loader::Image;

/// Loads whose value is the same on every run. Printed as a reference instead, such a
/// value would need a definition only the binary holds. Tells whether there were any.
pub fn fold_constant_data(ir: &mut FunctionIr, image: &Image) -> bool {
    fn fold(expr: &mut Expr, image: &Image) {
        for child in children_mut(expr) {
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
    fn folds(expr: &Expr, image: &Image) -> bool {
        matches!(expr, Expr::Load { addr, width, signed }
            if fixed_load(image, addr, *width, *signed).is_some())
            || children(expr).into_iter().any(|child| folds(child, image))
    }
    let holds_one = |block: &Block| {
        let mut operands = block.stmts.iter().flat_map(Stmt::operands);
        operands.any(|operand| folds(operand, image))
    };
    let Some(first) = ir.code.blocks.iter().position(holds_one) else {
        return false;
    };
    let blocks = &mut ir.code.blocks[first..];
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            fold(operand, image);
        }
    }
    true
}

/// What a load gives on every run, if that is known: read-only data, and the entries of
/// the global offset table that never change.
pub(crate) fn fixed_load(image: &Image, addr: &Expr, width: u8, signed: bool) -> Option<Expr> {
    let Expr::Const(address, _) = addr else {
        return None;
    };
    let bytes = vlk_arch::arch::pointer_bytes(image.isa);
    let whole = |address, width| {
        constant(image, address, width)
            .map(|value| crate::lift::origins::word(image, address, value))
            .or_else(|| {
                (width == bytes)
                    .then(|| table_entry(image, address))
                    .flatten()
            })
    };
    let within = address % u64::from(bytes);
    let value = if width < bytes
        && within + u64::from(width) <= u64::from(bytes)
        && let Some(word) = whole(address - within, bytes)
        && word.is_address()
    {
        let below = if image.byte_order() == Some(object::Endianness::Big) {
            u64::from(bytes - width) - within
        } else {
            within
        };
        Expr::bin(BinOp::Shr, word, Expr::number(8 * below)).low(8 * width)
    } else {
        whole(*address, width)?
    };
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
        if image.local_entry(address)
            || image.section_at(value).is_some()
            || holds_mips_page(image, value)
        {
            Expr::address(value)
        } else {
            Expr::number(value)
        },
    )
}

/// Whether an entry of `value` gives what MIPS code reaches around it, up to 32 KiB away,
/// with the low half of an address: nothing need lie there itself.
fn holds_mips_page(image: &Image, value: u64) -> bool {
    matches!(image.isa, Isa::Mips32 | Isa::Mips64)
        && value != 0
        && value.trailing_zeros() >= 16
        && image.sections.iter().any(|section| {
            section.vaddr < value.saturating_add(0x8000)
                && section.vaddr.saturating_add(section.size) > value - 0x8000
        })
}

/// The value at `address` that is the same on every run: constant data outside the import
/// slots, or a word of the code that no dynamic relocation writes.
pub(crate) fn constant(image: &Image, address: u64, width: u8) -> Option<u64> {
    if !matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    let end = address.checked_add(u64::from(width))?;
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
    let bytes = image.read_vaddr(address, u64::from(width))?;
    Some(image.value(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_ir::ir::{Stmt, StmtKind};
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
        }) = ir.code.blocks[0].stmts.pop()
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
        // Its low word is one where an address fits in it, and a byte of it none.
        assert_eq!(folded(&image, load(DATA, 4, false)), Expr::address(0x1004));
        let byte = folded(&image, load(DATA + 1, 1, false));
        let shifted = Expr::bin(BinOp::Shr, Expr::address(0x1004), Expr::number(8));
        assert_eq!(byte, shifted.low(8));
        assert!(!matches!(byte, Expr::Const(..)));
        // The distance of a thread's variable from its block.
        assert_eq!(
            folded(&image, load(DATA + 8, 8, false)),
            Expr::number(u64::MAX)
        );
        image.sections[1].read_only = false;
        assert_eq!(folded(&image, load(DATA, 8, false)), load(DATA, 8, false));
    }

    #[test]
    fn a_mips_entry_of_a_page_is_an_address_though_nothing_lies_there() {
        let mut image = data_image();
        image.isa = Isa::Mips64;
        image.constant_sections.clear();
        image.sections[1].name = ".got".to_owned();
        for (section, near) in [(0x1_0208, true), (0x2_fff8, true), (0x3_8000, false)] {
            image.sections[0].vaddr = section;
            let page = (section + 0x8000) & !0xffff;
            let page = if near { page } else { 0x3_0000 };
            image.bytes[16..24].copy_from_slice(&page.to_le_bytes());
            let found = folded(&image, load(DATA, 8, false));
            assert_eq!(found, Expr::number(page));
            assert_eq!(found.is_address(), near, "{section:#x}");
        }
    }

    #[test]
    fn other_memory_keeps_its_loads() {
        let image = data_image();
        for kept in [
            load(DATA + 12, 8, false),
            load(DATA + 16, 4, false),
            load(0x1000, 4, false),
            Expr::load(
                Expr::bin(BinOp::Add, Expr::number(DATA), Expr::reg(0, 64)),
                4,
            ),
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
