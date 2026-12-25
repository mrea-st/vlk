use super::*;
use vlk_smt::smt::Proofs;

#[test]
fn virtual_target_substitution_smt() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for arch in ["x64", "a64"] {
        let (program, joined) =
            crate::render::tests::fixture_function(&format!("cpp_virtual_{arch}.elf"), "any_area");
        let before = crate::render::tests::with_table_loaded_apart(joined);
        let mut after = before.clone();
        let symbols = super::super::callee_names(&program);
        let function_symbols = FunctionSymbols::new(&symbols);
        vlk_analysis::passes::call_targets::inline_target_loads(&mut after, |_, call| {
            keeps_target(call, &function_symbols)
        });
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
            format!("C++ vtable target {arch}"),
            &observe(&before),
            &observe(&after),
        );
    }
    proofs.check();
}
