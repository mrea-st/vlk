use super::*;
use crate::render::{FunctionSymbols, Symbols};
use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

#[test]
fn conditional_break_keeps_the_branch_origin() {
    use vlk_ir::ir::{BinOp, Block, Cond, RegRef};
    use vlk_types::types::{CType, Param};

    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.addr = 0x1000;
    ir.name = Some("loop_effect".into());
    ir.params = vec![
        Param {
            index: 7,
            name: "value".into(),
            ty: CType::U64,
        },
        Param {
            index: 6,
            name: "pointer".into(),
            ty: CType::pointer_to(CType::U32),
        },
    ];
    let mut tail = Vec::new();
    for offset in 0..8 {
        tail.push(Stmt {
            at: Some(0x1040 + offset * 4),
            kind: StmtKind::Store {
                addr: Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::Const(offset * 4)),
                value: Expr::Const(offset),
                width: 4,
            },
        });
    }
    tail.push(Stmt {
        at: Some(0x1060),
        kind: StmtKind::Ret {
            value: Expr::reg(7, 64),
        },
    });
    ir.blocks = vec![
        Block {
            start: 0x1000,
            stmts: vec![Stmt {
                at: Some(0x1005),
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(7, 64),
                    rhs: Expr::Const(0),
                    target: 0x1040,
                },
            }],
        },
        Block {
            start: 0x1010,
            stmts: vec![
                Stmt {
                    at: Some(0x1010),
                    kind: StmtKind::Store {
                        addr: Expr::reg(6, 64),
                        value: Expr::Const(1),
                        width: 4,
                    },
                },
                Stmt {
                    at: Some(0x1015),
                    kind: StmtKind::Brif {
                        cond: Cond::Eq,
                        lhs: Expr::reg(7, 64),
                        rhs: Expr::Const(7),
                        target: 0x1040,
                    },
                },
            ],
        },
        Block {
            start: 0x1020,
            stmts: vec![
                Stmt {
                    at: Some(0x1020),
                    kind: StmtKind::Assign {
                        dest: RegRef {
                            index: 7,
                            width: 64,
                        },
                        value: Expr::bin(BinOp::Sub, Expr::reg(7, 64), Expr::Const(1)),
                    },
                },
                Stmt {
                    at: Some(0x1025),
                    kind: StmtKind::Br { target: 0x1000 },
                },
            ],
        },
        Block {
            start: 0x1040,
            stmts: tail,
        },
    ];
    let symbols = Symbols::default();
    let mut view = FunctionSymbols::new(&symbols);
    view.addresses = true;
    let rendered =
        crate::render::function::render_with_symbols(&ir, &[], &view, &[], None).unwrap();
    assert!(
        rendered
            .code
            .lines()
            .any(|line| line.trim_start().starts_with("break;") && line.contains("/* 0x1015 */")),
        "{}",
        rendered.code
    );
}

#[test]
fn map_skips_literals_and_preserves_line_numbers_and_full_addresses() {
    let code = "puts(\" /* 0x42 */\"); /* 0x0 */ /* annotation */\n// /* 0x43 */\nreturn 7; /* 0xffffffffffffffff */\n/* 0x10000000000000000 */\n";
    assert_eq!(
        instruction_addresses(code),
        BTreeMap::from([
            (1, vec!["0x0".to_owned()]),
            (3, vec!["0xffffffffffffffff".to_owned()]),
        ])
    );
}

#[test]
fn zero_and_maximum_origins_survive_rendering_and_unknown_stays_absent() {
    let symbols = Symbols::default();
    let mut view = FunctionSymbols::new(&symbols);
    for at in [None, Some(0), Some(u64::MAX)] {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt {
                at,
                kind: StmtKind::Ret {
                    value: Expr::Const(7),
                },
            }],
        );
        view.addresses = false;
        let plain =
            crate::render::function::render_with_symbols(&ir, &[], &view, &[], None).unwrap();
        view.addresses = true;
        let annotated =
            crate::render::function::render_with_symbols(&ir, &[], &view, &[], None).unwrap();
        match at {
            Some(address) => assert!(
                annotated
                    .code
                    .contains(&format!("return 7; /* 0x{address:x} */")),
                "{}",
                annotated.code
            ),
            None => assert_eq!(annotated, plain),
        }
        assert!(!plain.code.contains("/* 0x"));
    }
}

#[test]
fn rendering_ends_with_an_error_once_its_deadline_passed() {
    let ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(Expr::Const(7))]);
    let symbols = Symbols::default();
    let deadline = std::time::Instant::now() - std::time::Duration::from_secs(1);
    let rendered = crate::render::function::render_with_symbols(
        &ir,
        &[],
        &FunctionSymbols::new(&symbols),
        &[],
        Some(deadline),
    );
    assert!(matches!(rendered, Err(vlk_base::error::Error::TimedOut)));
}
