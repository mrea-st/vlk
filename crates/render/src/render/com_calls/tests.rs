use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_smt::smt::Proofs;

#[test]
fn com_vtable_target_substitution_smt() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for arch in ["x86_64", "i686"] {
        let (program, joined) =
            crate::render::tests::fixture_function(&format!("com_{arch}.dll"), "com_release");
        let before = crate::render::tests::with_table_loaded_apart(joined);
        let mut after = before.clone();
        vlk_analysis::passes::call_targets::inline_com_tables(
            &mut after,
            super::super::callee_names(&program).target_format,
        );
        assert_eq!(
            after.code.blocks[0].stmts.len() + 1,
            before.code.blocks[0].stmts.len()
        );
        let observe = |ir: &FunctionIr| {
            let mut statements = Vec::new();
            for stmt in &ir.code.blocks[0].stmts {
                match stmt {
                    Stmt {
                        kind:
                            StmtKind::Call(Call {
                                through: Some(through),
                                ..
                            }),
                        ..
                    } => {
                        statements.push(Stmt::ret(through.clone()));
                        break;
                    }
                    other => statements.push(other.clone()),
                }
            }
            statements
        };
        proofs.program(
            format!("COM vtable target {arch}"),
            &observe(&before),
            &observe(&after),
        );
    }
    proofs.check();
}
