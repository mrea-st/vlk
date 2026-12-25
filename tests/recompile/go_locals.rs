use super::*;
use vlk::ir::{CallOutput, RegRef, VARIABLE_BASE};

#[test]
fn copies_across_branches_preserve_snapshots_and_remove_redundant_names() {
    let program = common::Program::default();
    let (source, saved) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut combined = String::new();
    for overwrite in [false, true] {
        let name = if overwrite {
            "keep_snapshot"
        } else {
            "fold_copy"
        };
        let mut ir = synthetic_ir(
            name,
            vec![
                Param::new(7, "input", CType::U64),
                Param::new(6, "flag", CType::U64),
            ],
            CType::U64,
            vec![
                assign(
                    source,
                    64,
                    Expr::bin(BinOp::Xor, Expr::reg(7, 64), Expr::number(123)),
                ),
                Stmt::brif(Cond::Eq, Expr::reg(6, 64), Expr::number(0), 2),
            ],
        );
        for start in [1, 2] {
            ir.code.blocks.push(Block {
                start,
                stmts: vec![assign(saved, 64, Expr::reg(source, 64)), Stmt::branch(3)],
            });
        }
        let mut tail = Vec::new();
        if overwrite {
            tail.push(assign(
                source,
                64,
                Expr::bin(BinOp::Add, Expr::reg(source, 64), Expr::number(1)),
            ));
        }
        tail.push(Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::reg(saved, 64),
            Expr::reg(source, 64),
        )));
        ir.code.blocks.push(Block {
            start: 3,
            stmts: tail,
        });
        ir.types.value_types = [(source, CType::U64), (saved, CType::U64)].into();
        let symbols = vlk::render::Symbols {
            variable_names: [((ir.addr, saved), "snapshot".into())]
                .into_iter()
                .collect(),
            ..Default::default()
        };
        let code = program.render(&ir, &[], &symbols, &[]);
        if !overwrite {
            assert!(!code.contains("snapshot"), "{code}");
        }
        combined.push_str(&code);
    }
    syntax::run_printed(
        &program.joined(&combined),
        "",
        "for (uint64_t i = 0; i < 100; ++i) { uint64_t x = i * UINT64_C(0xfedcba987654321); for (uint64_t flag = 0; flag < 2; ++flag) { uint64_t value = x ^ 123; if (fold_copy(x, flag) != value + value || keep_snapshot(x, flag) != value + value + 1) return 1; } } return 0;",
    );
}

#[test]
fn incoming_go_parameter_spills_reuse_parameters() {
    let slot = slot(16);
    let result = VARIABLE_BASE;
    let mut ir = synthetic_ir(
        "saved_go_argument",
        vec![
            Param::new(0, "first", CType::U64),
            Param::new(3, "second", CType::U64),
        ],
        CType::U64,
        vec![
            Stmt::store(slot.clone(), Expr::reg(3, 64), 8),
            call(
                Convention::GoAmd64,
                Some(0x1000),
                Some(vec![Expr::reg(0, 64)]),
                vec![
                    CallOutput {
                        register: 0,
                        dest: RegRef::new(result, 64),
                    },
                    CallOutput {
                        register: 3,
                        dest: RegRef::new(3, 64),
                    },
                ],
                None,
            ),
            Stmt::ret(Expr::bin(
                BinOp::Xor,
                Expr::reg(result, 64),
                Expr::load(slot, 8),
            )),
        ],
    );
    ir.declaration.convention = Convention::GoAmd64;
    ir.frame.stack_spills = Some((8, 24));
    ir.types.value_types.insert(result, CType::U64);
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, "go_result".into())].into_iter().collect(),
        function_returns: [(0x1000, CType::U64)].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(!code.contains("[sp"), "{code}");
    assert!(code.contains("second"), "{code}");
    assert!(!code.contains("rsp"), "{code}");
    assert!(!code.contains("vlk_entry_stack_pointer"), "{code}");
    let helpers = "uint64_t go_result(uint64_t x) { return x + 17; }";
    syntax::run_printed(
        &code,
        helpers,
        "for (uint64_t i = 0; i < 100; ++i) { uint64_t x = i * UINT64_C(0xfedcba987654321), y = ~x; if (saved_go_argument(x, y) != ((x + 17) ^ y)) return 1; } return 0;",
    );
    ir.name = Some("saved_go_pointer".into());
    ir.declaration.params[1].ty = CType::pointer_to(CType::int(1, false));
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(!code.contains("[sp"), "{code}");
    syntax::run_printed(
        &code,
        helpers,
        "uint8_t data[2]; for (uint64_t i = 0; i < 100; ++i) { uint8_t *p = &data[i % 2]; if (saved_go_pointer(i, p) != ((i + 17) ^ (uintptr_t)p)) return 1; } return 0;",
    );
}

#[test]
fn copy_chains_keep_values_from_before_source_overwrites() {
    let (source, first, second) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let mut ir = synthetic_ir(
        "copy_chain",
        vec![Param::new(7, "input", CType::U64)],
        CType::U64,
        vec![
            assign(
                source,
                64,
                Expr::bin(BinOp::Xor, Expr::reg(7, 64), Expr::number(123)),
            ),
            assign(first, 64, Expr::reg(source, 64)),
            assign(second, 64, Expr::reg(first, 64)),
            assign(
                source,
                64,
                Expr::bin(BinOp::Add, Expr::reg(source, 64), Expr::number(1)),
            ),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(second, 64),
                Expr::reg(source, 64),
            )),
        ],
    );
    ir.types.value_types = [
        (source, CType::U64),
        (first, CType::U64),
        (second, CType::U64),
    ]
    .into();
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("return "), "{code}");
    syntax::run_printed(
        &code,
        "",
        "for (uint64_t i = 0; i < 100; ++i) { uint64_t x = i * UINT64_C(0xfedcba987654321), value = x ^ 123; if (copy_chain(x) != value + value + 1) return 1; } return 0;",
    );
}
