use super::*;

use vlk_base::target::Isa;
use vlk_ir::ir::{RegRef, Stmt};

#[test]
fn smt_normalized_pointers_preserve_assignments_and_addresses() {
    use vlk_smt::smt::Proofs;

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // `normalize` reads neither the architecture nor an element size, so
    // one of each with the phases and steps that wrap is enough.
    let (isa, size) = (Isa::X86_64, 24u64);
    for phase in [1, size / 2, size - 1, u64::MAX, 1 << 63] {
        for delta in [0, size, size * 2, u64::MAX, 1 << 63] {
            let register = VARIABLE_BASE;
            let before = Expr::unfolded(BinOp::Add, Expr::reg(register, 64), Expr::number(delta));
            let mut ir = FunctionIr::single_block(isa, vec![]);
            ir.code.blocks = vec![vlk_ir::ir::Block {
                start: 0,
                stmts: vec![
                    Stmt::assign(
                        RegRef {
                            index: register,
                            width: 64,
                        },
                        Expr::reg(7, 64),
                    ),
                    Stmt::assign(
                        RegRef {
                            index: register,
                            width: 64,
                        },
                        before.clone(),
                    ),
                    Stmt::store(before, Expr::number(0), 1),
                ],
            }];
            let original = ir.code.blocks[0].stmts.clone();
            assert_eq!(normalize(&mut ir, &[(register, phase)]), vec![register]);
            let substitution = [(
                register,
                Expr::unfolded(BinOp::Sub, Expr::reg(register, 64), Expr::number(phase)),
            )];
            for (original, stmt) in original.iter().zip(&ir.code.blocks[0].stmts) {
                let (value, assigned) = match &stmt.kind {
                    StmtKind::Assign { value, .. } => (value, true),
                    StmtKind::Store { addr, .. } => (addr, false),
                    _ => unreachable!(),
                };
                let value = vlk_ir::ir::visit::substitute_values(value.clone(), &substitution);
                let mut restored = if assigned {
                    Expr::unfolded(BinOp::Add, value, Expr::number(phase))
                } else {
                    value
                };
                let mut original = match &original.kind {
                    StmtKind::Assign { value, .. } => value.clone(),
                    StmtKind::Store { addr, .. } => addr.clone(),
                    _ => unreachable!(),
                };
                let renamed = rustc_hash::FxHashMap::from_iter([(register, 0), (7, 1)]);
                vlk_ir::ir::visit::rename_registers(&mut original, &renamed);
                vlk_ir::ir::visit::rename_registers(&mut restored, &renamed);
                proofs.expression(
                    format!("{isa:?} size {size} phase {phase} delta {delta} assign {assigned}"),
                    &original,
                    &restored,
                    64,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn partial_reads_and_writes_keep_the_original_pointer() {
    for width in [8, 16, 32] {
        for partial_write in [false, true] {
            let register = VARIABLE_BASE;
            let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
            ir.code.blocks = vec![vlk_ir::ir::Block {
                start: 0,
                stmts: vec![
                    Stmt::assign(
                        RegRef {
                            index: register,
                            width: 64,
                        },
                        Expr::number(0),
                    ),
                    Stmt::assign(
                        RegRef {
                            index: register,
                            width: if partial_write { width } else { 64 },
                        },
                        Expr::reg(register, if partial_write { 64 } else { width }),
                    ),
                ],
            }];
            let before = format!("{:?}", ir.code.blocks);
            assert!(normalize(&mut ir, &[(register, 4)]).is_empty());
            assert_eq!(format!("{:?}", ir.code.blocks), before);
        }
    }
}

#[test]
fn an_incoming_local_value_is_not_represented_as_an_element_pointer() {
    let register = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                RegRef {
                    index: register,
                    width: 64,
                },
                Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::number(16)),
            ),
            Stmt::store(Expr::reg(register, 64), Expr::number(0), 1),
        ],
    );
    let before = format!("{:?}", ir.code.blocks);
    assert!(normalize(&mut ir, &[(register, 8)]).is_empty());
    assert_eq!(format!("{:?}", ir.code.blocks), before);
}
