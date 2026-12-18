use super::*;
use vlk_smt::smt::Proofs;

#[test]
fn virtual_target_substitution_smt() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for arch in ["x64", "a64"] {
        let (program, before) =
            crate::render::tests::fixture_function(&format!("cpp_virtual_{arch}.elf"), "any_area");
        let mut after = before.clone();
        let symbols = super::super::callee_names(&program);
        vlk_analysis::passes::call_targets::inline_target_loads(&mut after, |ir, call| {
            keeps_target(ir, call, &symbols)
        });
        assert_eq!(
            after.blocks[0].stmts.len() + 1,
            before.blocks[0].stmts.len()
        );
        let observe = |ir: &FunctionIr| {
            let mut statements = Vec::new();
            for stmt in &ir.blocks[0].stmts {
                match stmt {
                    Stmt::Call {
                        through: Some(through),
                        ..
                    } => {
                        statements.push(Stmt::Ret {
                            value: through.clone(),
                            at: None,
                        });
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
