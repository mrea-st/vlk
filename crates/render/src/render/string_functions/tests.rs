use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, FunctionIr, RegRef};
use vlk_types::types::{CType, Param};

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 1,
        signed: false,
    }
}

#[test]
fn repeated_value_expansion_stops_before_exhausting_memory() {
    let value = Expr::choice(
        Cond::Eq,
        load(Expr::reg(1, 64)),
        Expr::number(0),
        Expr::reg(0, 64),
        Expr::reg(0, 64),
    );
    let nodes = vec![Node::Stmt(assign(0, value)); 64];
    let mut paths = Vec::new();
    let budget = &mut { STATEMENTS };
    assert!(
        execute(
            Following::only(&nodes),
            State::default(),
            &mut paths,
            budget
        )
        .is_none()
    );
    assert!(paths.is_empty());
}

#[test]
fn affine_states_and_unsigned_byte_classes_have_symbolic_proofs() {
    use vlk_smt::smt::Proofs;

    assert!(Proofs::available(), "string effect proofs require z3");
    let mut proofs = Proofs::default();
    for offset in [0, 1, u64::MAX, 1 << 63] {
        let value = Expr::unfolded(
            BinOp::Sub,
            Expr::unfolded(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::unfolded(BinOp::Add, Expr::reg(1, 64), Expr::number(offset)),
            ),
            Expr::reg(0, 64),
        );
        proofs.expression(
            format!("string state/{offset}"),
            &value,
            &sum(value.clone()),
            64,
        );
    }
    let a = "(bvand r0 (_ bv255 64))";
    let b = "(bvand r1 (_ bv255 64))";
    let zero = "(_ bv0 64)";
    let az = format!("(= {a} {zero})");
    let bz = format!("(= {b} {zero})");
    let classes = [
        (format!("(and {az} {bz})"), [0, 0]),
        (format!("(and {az} (not {bz}))"), [0, 1]),
        (format!("(and (not {az}) {bz})"), [1, 0]),
        (format!("(and (not {az}) (= {a} {b}))"), [1, 1]),
        (
            format!("(and (not {az}) (not {bz}) (bvult {a} {b}))"),
            [1, 2],
        ),
        (
            format!("(and (not {az}) (not {bz}) (bvugt {a} {b}))"),
            [2, 1],
        ),
    ];
    let partition = classes
        .iter()
        .map(|(class, _)| class.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    proofs.predicate(
        "unsigned byte partition",
        "true",
        &format!("(or {partition})"),
    );
    for (class, pair) in &classes {
        for cond in [
            Cond::Eq,
            Cond::Ne,
            Cond::Cc,
            Cond::Cs,
            Cond::Hi,
            Cond::Ls,
            Cond::Lt,
            Cond::Le,
            Cond::Gt,
            Cond::Ge,
        ] {
            let expected = vlk_ir::ir::semantics::holds(cond, pair[0], pair[1], 32);
            let predicate = vlk_smt::smt::condition(cond, a, b, 32);
            proofs.predicate(
                format!("byte class/{pair:?}/{cond:?}"),
                "true",
                &format!("(=> {class} (= {predicate} {expected}))"),
            );
        }
    }
    proofs.check();
}

fn scan(isa: Isa, pointer: bool) -> FunctionIr {
    let mut ir = FunctionIr::single_block(isa, vec![]);
    ir.name = Some(
        if pointer {
            "pointer_length"
        } else {
            "index_length"
        }
        .to_owned(),
    );
    ir.declaration.params = vec![Param {
        index: 2,
        name: "source".to_owned(),
        ty: CType::pointer_to(CType::Int {
            bytes: 1,
            signed: false,
        }),
    }];
    ir.declaration.ret_type = CType::U64;
    let address = if pointer {
        Expr::reg(3, 64)
    } else {
        Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(3, 64))
    };
    let result = if pointer {
        Expr::bin(BinOp::Sub, Expr::reg(3, 64), Expr::reg(2, 64))
    } else {
        Expr::reg(3, 64)
    };
    ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(
                    3,
                    if pointer {
                        Expr::reg(2, 64)
                    } else {
                        Expr::number(0)
                    },
                ),
                Stmt::branch(10),
            ],
        },
        Block {
            start: 10,
            stmts: vec![
                assign(4, load(address)),
                assign(3, Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::number(1))),
                Stmt::brif(Cond::Ne, Expr::reg(4, 64), Expr::number(0), 10),
            ],
        },
        Block {
            start: 20,
            stmts: vec![Stmt::ret(Expr::bin(BinOp::Sub, result, Expr::number(1)))],
        },
    ];
    ir
}

#[test]
fn scalar_lengths_compile_and_match_native_for_both_targets() {
    for (label, isa) in [("x86_64", Isa::X86_64), ("aarch64", Isa::AArch64)] {
        let mut source = String::from("#include <stdint.h>\n#include <string.h>\n");
        for pointer in [false, true] {
            let ir = scan(isa, pointer);
            let rendered =
                crate::render::render_with_dependencies(&ir, &[], &Default::default(), &[]);
            assert_eq!(
                rendered.inline_functions,
                vec![InlineFunction {
                    function: "strlen".to_owned(),
                    bytes: None
                }],
                "{}",
                rendered.code
            );
            assert!(
                rendered.code.contains("__builtin_strlen"),
                "{}",
                rendered.code
            );
            source.push_str(&rendered.code);
        }
        source.push_str("int main(void) { unsigned char s[4]; for (unsigned a=0;a<256;++a) for (unsigned b=0;b<256;++b) for (unsigned n=0;n<3;++n) { s[0]=a; s[1]=b; s[2]=127; s[n]=0; s[3]=0; if(index_length(s)!=strlen((char *)s) || pointer_length(s)!=strlen((char *)s)) return 1; } return 0; }\n");
        let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("target/string-function-tests");
        std::fs::create_dir_all(&directory).unwrap();
        let input = directory.join(format!("{label}.c"));
        let output = directory.join(label);
        std::fs::write(&input, &source).unwrap();
        let compiled = std::process::Command::new("clang")
            .args(["-std=c11", "-Werror", "-O2"])
            .arg(&input)
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        assert!(
            compiled.status.success(),
            "{}\n{source}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        assert!(
            std::process::Command::new(&output)
                .status()
                .unwrap()
                .success()
        );
    }
}

fn rendered(ir: &FunctionIr) -> crate::render::Rendered {
    crate::render::render_with_dependencies(ir, &[], &Default::default(), &[])
}

#[test]
fn a_search_that_code_follows_is_a_call_and_an_offset_from_it() {
    let mut ir = scan(Isa::X86_64, false);
    ir.code.blocks[2].stmts.insert(
        0,
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::number(64)),
            Expr::reg(3, 64),
            8,
        ),
    );
    let rendered = rendered(&ir);
    assert_eq!(rendered.inline_functions.len(), 1, "{}", rendered.code);
    assert!(!rendered.code.contains("while"), "{}", rendered.code);
    assert!(rendered.code.contains(" + 1"), "{}", rendered.code);
}

#[test]
fn a_search_whose_first_byte_is_tested_before_the_loop_is_one_call() {
    let mut ir = scan(Isa::X86_64, false);
    let test = |cond, addr, target| Stmt::brif(cond, load(addr), Expr::number(0), target);
    let next = Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(3, 64));
    ir.code.blocks[0].stmts = vec![
        assign(3, Expr::number(0)),
        test(Cond::Eq, Expr::reg(2, 64), 30),
    ];
    ir.code.blocks[1].stmts = vec![
        assign(3, Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::number(1))),
        test(Cond::Ne, next, 10),
    ];
    ir.code.blocks[2].stmts = vec![Stmt::ret(Expr::reg(3, 64))];
    ir.code.blocks.push(Block {
        start: 30,
        stmts: vec![Stmt::ret(Expr::number(0))],
    });
    let rendered = rendered(&ir);
    assert_eq!(rendered.inline_functions.len(), 1, "{}", rendered.code);
    assert!(
        !rendered.code.contains("while") && !rendered.code.contains("if ("),
        "{}",
        rendered.code
    );
}

#[test]
fn different_steps_reads_and_writes_keep_the_loop() {
    for kind in 1..9 {
        let mut ir = scan(Isa::X86_64, false);
        match kind {
            1 => {
                ir.code.blocks[1].stmts[1] =
                    assign(3, Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::number(2)))
            }
            2 => {
                ir.code.blocks[1].stmts[1] =
                    assign(3, Expr::bin(BinOp::Sub, Expr::reg(3, 64), Expr::number(1)))
            }
            3 => ir.code.blocks[1]
                .stmts
                .insert(0, Stmt::store(Expr::reg(2, 64), Expr::number(0), 1)),
            4 => ir.code.blocks[1]
                .stmts
                .insert(0, assign(5, load(Expr::reg(2, 64)))),
            5 => {
                let StmtKind::Assign {
                    value: Expr::Load { width, .. },
                    ..
                } = &mut ir.code.blocks[1].stmts[0].kind
                else {
                    unreachable!()
                };
                *width = 2;
            }
            6 => {
                let StmtKind::Assign { dest, .. } = &mut ir.code.blocks[1].stmts[1].kind else {
                    unreachable!()
                };
                dest.width = 32;
            }
            7 => {
                let StmtKind::Brif { cond, .. } = &mut ir.code.blocks[1].stmts[2].kind else {
                    unreachable!()
                };
                *cond = Cond::Eq;
            }
            _ => {
                let StmtKind::Assign { dest, .. } = &mut ir.code.blocks[1].stmts[0].kind else {
                    unreachable!()
                };
                dest.width = 8;
            }
        }
        let rendered = rendered(&ir);
        assert!(
            rendered.inline_functions.is_empty(),
            "{kind}: {}",
            rendered.code
        );
        assert!(
            !rendered.code.contains("__builtin_strlen"),
            "{kind}: {}",
            rendered.code
        );
    }
}

/// `while (*a && *a == *b) a++, b++;` and a branch on whether both ended.
#[test]
fn a_comparison_decides_the_branch_after_it() {
    let byte = |register| load(Expr::reg(register, 64));
    let jump = |cond, lhs, rhs, target| Stmt::brif(cond, lhs, rhs, target);
    let returned = |value| Stmt::ret(Expr::number(value));
    let next = |register| assign(register, add(Expr::reg(register, 64), Expr::number(1)));
    let block = |start, stmts| Block { start, stmts };
    let mut ir = scan(Isa::X86_64, false);
    let mut other = ir.declaration.params[0].clone();
    other.index = 3;
    other.name = "other".to_owned();
    ir.declaration.params.push(other);
    ir.code.blocks = vec![
        block(
            0,
            vec![
                assign(4, byte(2)),
                assign(5, byte(3)),
                jump(Cond::Ne, Expr::reg(4, 64), Expr::reg(5, 64), 30),
            ],
        ),
        block(
            10,
            vec![
                next(2),
                next(3),
                jump(Cond::Ne, Expr::reg(4, 64), Expr::number(0), 0),
            ],
        ),
        block(20, vec![returned(7)]),
        block(30, vec![returned(9)]),
    ];
    let rendered = rendered(&ir);
    assert_eq!(
        rendered.inline_functions,
        [InlineFunction {
            function: "strcmp".to_owned(),
            bytes: None
        }],
        "{}",
        rendered.code
    );
}

#[test]
fn a_comparison_whose_first_bytes_are_tested_before_the_loop_is_one_call() {
    let at = |register| load(add(Expr::reg(register, 64), Expr::reg(6, 64)));
    let jump = |cond, rhs, target| Stmt::brif(cond, Expr::reg(4, 64), rhs, target);
    let block = |start, stmts| Block { start, stmts };
    let mut ir = scan(Isa::X86_64, false);
    let mut other = ir.declaration.params[0].clone();
    other.index = 3;
    other.name = "other".to_owned();
    ir.declaration.params.push(other);
    ir.code.blocks = vec![
        block(
            0,
            vec![
                assign(4, load(Expr::reg(2, 64))),
                assign(5, load(Expr::reg(3, 64))),
                assign(6, Expr::number(1)),
                jump(Cond::Cc, Expr::reg(5, 64), 40),
            ],
        ),
        block(10, vec![jump(Cond::Hi, Expr::reg(5, 64), 50)]),
        block(20, vec![jump(Cond::Eq, Expr::number(0), 60)]),
        block(
            30,
            vec![
                assign(4, at(2)),
                assign(5, at(3)),
                assign(6, add(Expr::reg(6, 64), Expr::number(1))),
                jump(Cond::Cs, Expr::reg(5, 64), 10),
            ],
        ),
        block(40, vec![Stmt::ret(Expr::number(u64::MAX))]),
        block(50, vec![Stmt::ret(Expr::number(1))]),
        block(60, vec![Stmt::ret(Expr::number(0))]),
    ];
    let rendered = rendered(&ir);
    assert_eq!(rendered.inline_functions.len(), 1, "{}", rendered.code);
    assert!(!rendered.code.contains("while"), "{}", rendered.code);
}

/// A function of two strings and a count, in registers 2, 3 and 7.
fn comparing(blocks: Vec<(u64, Vec<Stmt>)>) -> FunctionIr {
    let mut ir = scan(Isa::X86_64, false);
    for (index, name) in [(3, "other"), (7, "count")] {
        let mut param = ir.declaration.params[0].clone();
        param.index = index;
        param.name = name.to_owned();
        ir.declaration.params.push(param);
    }
    ir.declaration.params[2].ty = CType::U64;
    ir.code.blocks = blocks
        .into_iter()
        .map(|(start, stmts)| Block { start, stmts })
        .collect();
    ir
}

#[test]
fn a_chain_of_byte_comparisons_is_one_call_of_its_length() {
    let mut blocks = Vec::new();
    for position in 0..3 {
        let first = 8 + 2 * position as u16;
        let second = first + 1;
        let at = |register| load(add(Expr::reg(register, 64), Expr::number(position)));
        let test = |cond, rhs, target| Stmt::brif(cond, Expr::reg(first, 64), rhs, target);
        let start = position * 10;
        blocks.extend([
            (
                start,
                vec![
                    assign(first, at(2)),
                    assign(second, at(3)),
                    test(Cond::Cc, Expr::reg(second, 64), 40),
                ],
            ),
            (start + 1, vec![test(Cond::Hi, Expr::reg(second, 64), 50)]),
            (start + 2, vec![test(Cond::Eq, Expr::number(0), 60)]),
        ]);
    }
    blocks.extend([
        (30, vec![Stmt::ret(Expr::number(0))]),
        (40, vec![Stmt::ret(Expr::number(u64::MAX))]),
        (50, vec![Stmt::ret(Expr::number(1))]),
        (60, vec![Stmt::ret(Expr::number(0))]),
    ]);
    let rendered = rendered(&comparing(blocks));
    assert_eq!(
        rendered.inline_functions,
        [InlineFunction {
            function: "strncmp".to_owned(),
            bytes: Some(3)
        }],
        "{}",
        rendered.code
    );
    assert!(!rendered.code.contains(" = "), "{}", rendered.code);
}

/// The loop ends where the byte is zero or the count is reached, in one condition. Before
/// it stand a test of the count that a later iteration may fail to pass, and one of
/// something else.
#[test]
fn a_counted_comparison_is_found_by_what_its_condition_chooses_by() {
    let at = |register| load(add(Expr::reg(register, 64), Expr::reg(6, 64)));
    let zero = || Expr::number(0);
    let both = Expr::choice(
        Cond::Ne,
        Expr::reg(4, 64),
        zero(),
        Expr::choice(
            Cond::Ne,
            Expr::reg(7, 64),
            Expr::reg(6, 64),
            Expr::number(1),
            zero(),
        ),
        zero(),
    );
    let order = |cond, target| Stmt::brif(cond, Expr::reg(4, 64), Expr::reg(5, 64), target);
    let rendered = rendered(&comparing(vec![
        (
            0,
            vec![Stmt::brif(Cond::Eq, Expr::reg(3, 64), Expr::number(64), 60)],
        ),
        (5, vec![Stmt::brif(Cond::Eq, Expr::reg(7, 64), zero(), 60)]),
        (8, vec![assign(6, zero())]),
        (
            10,
            vec![
                assign(4, at(2)),
                assign(5, at(3)),
                assign(6, add(Expr::reg(6, 64), Expr::number(1))),
                order(Cond::Cc, 40),
            ],
        ),
        (20, vec![order(Cond::Hi, 50)]),
        (30, vec![Stmt::brif(Cond::Ne, both, zero(), 10)]),
        (35, vec![Stmt::ret(zero())]),
        (40, vec![Stmt::ret(Expr::number(u64::MAX))]),
        (50, vec![Stmt::ret(Expr::number(1))]),
        (60, vec![Stmt::ret(zero())]),
    ]));
    assert_eq!(
        rendered.inline_functions,
        [InlineFunction {
            function: "strncmp".to_owned(),
            bytes: None
        }],
        "{}",
        rendered.code
    );
}

/// The condition at the head of the loop makes the test before it hold only at first.
#[test]
fn a_test_that_holds_only_before_the_loop_does_not_hide_the_comparison() {
    let at = |register| load(add(Expr::reg(register, 64), Expr::reg(6, 64)));
    let zero = || Expr::number(0);
    let byte = |cond, rhs, target| Stmt::brif(cond, Expr::reg(4, 64), rhs, target);
    let count = |index, target| Stmt::brif(Cond::Eq, Expr::reg(7, 64), index, target);
    let rendered = rendered(&comparing(vec![
        (0, vec![count(zero(), 60)]),
        (5, vec![assign(6, zero())]),
        (10, vec![count(Expr::reg(6, 64), 60)]),
        (
            15,
            vec![
                assign(4, at(2)),
                assign(5, at(3)),
                byte(Cond::Cc, Expr::reg(5, 64), 40),
            ],
        ),
        (20, vec![byte(Cond::Hi, Expr::reg(5, 64), 50)]),
        (25, vec![byte(Cond::Eq, zero(), 60)]),
        (
            30,
            vec![
                assign(6, add(Expr::reg(6, 64), Expr::number(1))),
                Stmt::branch(10),
            ],
        ),
        (40, vec![Stmt::ret(Expr::number(u64::MAX))]),
        (50, vec![Stmt::ret(Expr::number(1))]),
        (60, vec![Stmt::ret(zero())]),
    ]));
    assert_eq!(rendered.inline_functions.len(), 1, "{}", rendered.code);
    assert!(!rendered.code.contains("while"), "{}", rendered.code);
}

#[test]
fn a_sign_extension_counts_the_bytes_it_keeps() {
    let extended = |value: Expr, width| Expr::SignExtend {
        value: Box::new(value),
        width,
    };
    for (value, width, expected) in [(8, 4, 8), (0x80, 1, -0x80), (0x8000_0000, 4, -0x8000_0000)] {
        let expected = expected as i64 as u64;
        let value = extended(Expr::number(value), width);
        assert_eq!(
            evaluate(&value, &Values::new(), &mut Vec::new()),
            Some(Expr::number(expected))
        );
    }
    let word = extended(Expr::reg(0, 64), 4);
    assert_eq!(narrow(word.clone(), 32), narrow(Expr::reg(0, 64), 32));
    assert_ne!(narrow(word, 64), Expr::reg(0, 64));
}
