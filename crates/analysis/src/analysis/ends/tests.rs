use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, FunctionIr, Stmt};
use vlk_loader::loader::Image;

const TABLE: u64 = 0x5000;
const SIZE: u64 = 32;

fn image() -> Image {
    let mut image = Image::from_code(Isa::RiscV64, TABLE, vec![0; 64]);
    image.data_symbols.insert(TABLE, "table".to_owned());
    image.data_sizes.insert(TABLE, SIZE);
    image.sections[0].size = SIZE;
    image
}

fn named(image: &Image, stmt: Stmt) -> bool {
    let mut ir = FunctionIr::single_block(Isa::RiscV64, vec![stmt]);
    super::name(&mut ir, image)
}

#[test]
fn the_end_of_an_object_counts_from_the_object() {
    let image = image();
    let mut ir =
        FunctionIr::single_block(Isa::RiscV64, vec![Stmt::ret(Expr::address(TABLE + SIZE))]);
    assert!(super::name(&mut ir, &image));
    let mut constants = Vec::new();
    for operand in ir.code.blocks[0].stmts[0].operands() {
        for part in vlk_ir::ir::visit::children(operand) {
            constants.push((part.clone(), part.is_address()));
        }
    }
    assert_eq!(
        constants,
        [(Expr::number(TABLE), true), (Expr::number(SIZE), false)]
    );
    assert!(!super::name(&mut ir, &image), "settled at once");
}

#[test]
fn a_place_that_is_no_end_or_something_elses_start_stays() {
    let end = Expr::address(TABLE + SIZE);
    let plain = image();
    for stmt in [
        Stmt::ret(Expr::number(TABLE + SIZE)),
        Stmt::ret(Expr::address(TABLE + SIZE - 4)),
        Stmt::ret(Expr::address(TABLE + SIZE + 4)),
        Stmt::ret(Expr::load(end.clone(), 4)),
        Stmt::store(end.clone(), Expr::number(0), 4),
    ] {
        assert!(!named(&plain, stmt.clone()), "{stmt:?}");
    }
    let mut followed = image();
    followed
        .data_symbols
        .insert(TABLE + SIZE, "next".to_owned());
    assert!(!named(&followed, Stmt::ret(end.clone())));
    let mut mapped = image();
    mapped.sections[0].size = 64;
    assert!(!named(&mapped, Stmt::ret(end)));
}
