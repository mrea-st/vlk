use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, FunctionIr, Stmt};
use vlk_types::types::{CType, Convention, StackParam};

fn load(offset: i64, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(vlk_ir::ir::memory::address(31, offset)),
        width,
        signed: false,
    }
}

fn function(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.convention = Convention::Aapcs64;
    ir.declaration.stack_params = (0..3)
        .map(|slot| StackParam {
            offset: slot * 8,
            size: 8,
            name: format!("a{slot}"),
            ty: if slot == 1 { CType::I64 } else { CType::U64 },
            position: slot as usize,
        })
        .collect();
    ir
}

#[test]
fn stack_parameter_names_avoid_c_keywords_and_existing_suffixes() {
    let mut ir = function(vec![Stmt::ret(load(4, 8))]);
    ir.name = Some("stack_keyword".to_owned());
    ir.declaration.stack_params[0].name = "constexpr".to_owned();
    ir.declaration.stack_params[1].name = "constexpr_2".to_owned();
    let code = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(code.contains("uint64_t constexpr_3"), "{code}");
}

#[test]
fn bytes_of_the_arguments_are_copied_from_a_pointer_on_32_bit_targets() {
    let place = vlk_ir::ir::memory::address(vlk_arch::arch::mips32::SP, 20);
    let mut ir = FunctionIr::single_block(Isa::Mips32, vec![Stmt::ret(Expr::load(place, 8))]);
    ir.name = Some("crossing".to_owned());
    ir.declaration.convention = Convention::O32;
    ir.declaration.stack_params = (0..3)
        .map(|slot| StackParam {
            offset: 16 + slot * 4,
            size: 4,
            name: format!("a{slot}"),
            ty: CType::U32,
            position: slot as usize,
        })
        .collect();
    let code = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(code.contains("incoming_bytes"), "{code}");
    assert!(!code.contains(")incoming_bytes"), "{code}");
}

#[test]
fn the_arguments_area_is_declared_where_its_start_is_set() {
    let mut ir = function(vec![Stmt::ret(load(4, 8))]);
    ir.name = Some("crossing".to_owned());
    let code = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(code.contains("unsigned char incoming_bytes[0x"), "{code}");
    assert!(!code.contains("sp"), "{code}");
}
