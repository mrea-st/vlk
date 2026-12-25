use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, Origin, StmtKind};
use vlk_loader::loader::Image;

use crate::lift::testing::lifted_image;

/// The constants the code of `isa` assigns, where relocations put `addresses` into it.
fn assigned(isa: Isa, code: &[u8], addresses: &[(u64, u64)]) -> Vec<(u64, Origin)> {
    let mut image = Image::from_code(isa, 0x1000, code.to_vec());
    image.relocated.complete = true;
    image.relocated.addresses = addresses.iter().copied().collect();
    lifted_image(image).code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign {
                value: Expr::Const(value, origin),
                ..
            } => Some((*value, *origin)),
            _ => None,
        })
        .collect()
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn an_immediate_is_an_address_only_where_a_relocation_puts_it() {
    // mov edi, 0x12; mov esi, 0x12; ret
    let code = [0xbf, 0x12, 0, 0, 0, 0xbe, 0x12, 0, 0, 0, 0xc3];
    assert_eq!(
        assigned(Isa::X86_64, &code, &[(0x1001, 0x12)]),
        [(0x12, Origin::Address), (0x12, Origin::Number)]
    );
}

#[test]
fn an_immediate_of_code_at_a_fixed_address_may_be_either() {
    // mov edi, 0x12; ret
    let mut image = Image::from_code(Isa::X86_64, 0x1000, vec![0xbf, 0x12, 0, 0, 0, 0xc3]);
    let origin = |image: Image| match &lifted_image(image).code.blocks[0].stmts[0].kind {
        StmtKind::Assign {
            value: Expr::Const(0x12, origin),
            ..
        } => *origin,
        other => panic!("{other:?}"),
    };
    assert!(!image.relocated.complete);
    assert_eq!(origin(image), Origin::Unknown);
    image = Image::from_code(Isa::X86_64, 0x1000, vec![0xbf, 0x12, 0, 0, 0, 0xc3]);
    image.relocated.complete = true;
    assert_eq!(origin(image), Origin::Number);
}

#[test]
fn a_moved_immediate_of_aarch64_code_is_a_number_wherever_the_code_lies() {
    let origin = |code: &[u32]| {
        let image = Image::from_code(Isa::AArch64, 0x1000, words(code));
        assert!(!image.relocated.complete);
        match &lifted_image(image).code.blocks[0].stmts[0].kind {
            StmtKind::Assign {
                value: Expr::Const(0x3000, origin),
                ..
            } => *origin,
            other => panic!("{other:?}"),
        }
    };
    // mov x1, #0x3000; ret
    assert_eq!(origin(&[0xd286_0001, 0xd65f_03c0]), Origin::Number);
    // movz x1, #0x3000; movk x1, #1, lsl #16; movk x1, #0, lsl #32;
    // movk x1, #0, lsl #48; ret
    assert_eq!(
        origin(&[
            0xd286_0001,
            0xf2a0_0021,
            0xf2c0_0001,
            0xf2e0_0001,
            0xd65f_03c0
        ]),
        Origin::Unknown
    );
}

#[test]
fn an_address_relative_to_the_program_counter_is_one() {
    // lea rdi, [rip + 0x10]; ret
    let lea = [0x48, 0x8d, 0x3d, 0x10, 0, 0, 0, 0xc3];
    assert_eq!(
        assigned(Isa::X86_64, &lea, &[]),
        [(0x1017, Origin::Address)]
    );
    // adrp x0, 0x3000; mov x1, #0x3000; ret
    let adrp = words(&[0xd000_0000, 0xd286_0001, 0xd65f_03c0]);
    assert_eq!(
        assigned(Isa::AArch64, &adrp, &[]),
        [(0x3000, Origin::Address), (0x3000, Origin::Number)]
    );
}

#[test]
fn the_halves_of_an_address_are_put_together_as_one() {
    // movw r0, #0x1234; movt r0, #0; bx lr
    let code = words(&[0xe301_0234, 0xe340_0000, 0xe12f_ff1e]);
    let halves = [(0x1000, 0x1234), (0x1004, 0x1234)];
    assert_eq!(
        assigned(Isa::Arm32, &code, &halves)[0],
        (0x1234, Origin::Part)
    );
    let first = Expr::Const(0x1234, Origin::Part);
    let low = Expr::bin(vlk_ir::ir::BinOp::And, first.clone(), Expr::number(0xffff));
    assert!(low == first && low.same_origins(&first));
    let whole = Expr::bin(vlk_ir::ir::BinOp::Or, low, Expr::number(0x5_0000));
    let address = Expr::address(0x5_1234);
    assert!(whole == address && whole.same_origins(&address));
}

#[test]
fn the_address_a_call_of_the_next_instruction_pushes_is_one() {
    // call 0x1005; pop eax; add eax, 0x10; ret
    let code = vec![0xe8, 0, 0, 0, 0, 0x58, 0x83, 0xc0, 0x10, 0xc3];
    let mut image = Image::from_code(Isa::I386, 0x1000, code);
    image.relocated.complete = true;
    let lifted = lifted_image(image);
    let pushed = lifted.code.blocks[0]
        .stmts
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Store {
                value: Expr::Const(value, origin),
                ..
            } => Some((*value, *origin)),
            _ => None,
        });
    assert_eq!(pushed, Some((0x1005, Origin::Address)));
}
