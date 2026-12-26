use super::*;

#[test]
fn combined_vector_prelude_compiles_and_runs() {
    let program = common::Program::default();
    let mut code = String::new();
    for name in ["first", "second"] {
        let ir = synthetic_ir(
            name,
            vec![Param::new(7, "x", CType::U64)],
            CType::U64,
            vec![Stmt::ret(Expr::Apply {
                op: vlk::ir::Operation::Lanes(vlk::ir::LaneOp::Add, 32),
                args: Box::new([Expr::reg(7, 64), Expr::number(0x0000_0001_0000_0001)]),
            })],
        );
        let standalone = program.render(&ir, &[], &Default::default(), &[]);
        assert!(standalone.starts_with("/* vlk prelude */\n"));
        assert_eq!(
            standalone
                .matches("static inline uint64_t vlk_add_lanes32")
                .count(),
            1
        );
        code.push_str(&standalone);
    }
    let combined = program.joined(&code);
    assert_eq!(
        combined
            .matches("static inline uint64_t vlk_add_lanes32")
            .count(),
        1
    );
    assert_eq!(combined.matches("/* vlk prelude */").count(), 1);
    let source = format!(
        "#include <stdint.h>\n{combined}\nint main(void) {{ return first(UINT64_MAX) != 0 || second(0) != UINT64_C(0x100000001); }}\n"
    );
    common::compiler::run_c("combined-prelude", &source);
}

#[test]
fn table_operation_definitions_match_the_interpreter() {
    let program = common::Program::default();
    use vlk::ir::Operation;
    let mut operations = Vec::new();
    for bits in [8, 16, 32, 64] {
        for tables in [2, 4, 8, 16] {
            operations.push(Operation::Permute { bits, tables });
        }
        operations.push(Operation::LaneMask(bits));
    }
    for constant in [0, 0x63, 0xff] {
        operations.push(Operation::Gf2Affine(constant));
    }
    for bits in [32, 64] {
        for parts in [2, 8] {
            for position in 0..parts {
                operations.push(Operation::Compress {
                    bits,
                    parts,
                    position,
                });
            }
        }
    }
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut code = String::new();
    let mut checks = String::new();
    for (number, op) in operations.into_iter().enumerate() {
        for sample in 0..4 {
            let args: Vec<Expr> = (0..op.arity().expect("a fixed count"))
                .map(|_| Expr::number(next()))
                .collect();
            let value = Expr::Apply {
                op,
                args: args.into(),
            };
            let expected = vlk::ir::semantics::evaluate(&value, &|_| None).expect("a value");
            let name = format!("f{number}_{sample}");
            let ir = synthetic_ir(&name, Vec::new(), CType::U64, vec![Stmt::ret(value)]);
            code.push_str(&program.render(&ir, &[], &Default::default(), &[]));
            checks.push_str(&format!(
                "    if ({name}() != UINT64_C({expected})) {{ printf(\"{name} %llx\\n\", (unsigned long long){name}()); failed = 1; }}\n"
            ));
        }
    }
    let combined = program.joined(&code);
    let source = format!(
        "#include <stdint.h>\n#include <stdio.h>\n{combined}\nint main(void) {{\n    int failed = 0;\n{checks}    return failed;\n}}\n"
    );
    common::compiler::run_c("table-operations", &source);
}
