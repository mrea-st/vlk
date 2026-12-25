use super::*;
use vlk::ir::{CallOutput, RegRef, VARIABLE_BASE};

#[test]
fn ignored_calls_keep_explicit_results_before_a_shared_epilogue() {
    let mut binary = common::compiler::assembled(
        "shared-result-epilogue",
        "aarch64-unknown-linux-gnu",
        ".text
.globl shared_result
.type shared_result,@function
shared_result:
cbz w0, 1f
mov w0, #-64
b 2f
1: mov w0, #42
2: nop
ret
.size shared_result, .-shared_result
.globl ignored_result_caller
.type ignored_result_caller,@function
ignored_result_caller:
stp x29, x30, [sp, #-16]!
bl shared_result
mov w0, #0
ldp x29, x30, [sp], #16
ret
.size ignored_result_caller, .-ignored_result_caller
",
    );
    let address = binary.find("shared_result").unwrap().addr;
    let printed = binary.decompile(address, None).unwrap();
    assert!(!printed.contains("void shared_result"), "{printed}");
    syntax::run_printed(
        &printed,
        "",
        "if ((uint32_t)shared_result(0) != 42 || (uint32_t)shared_result(1) != UINT32_C(0xffffffc0)) __builtin_trap();",
    );
}

#[test]
fn folded_calls_keep_the_temporary_integer_conversion() {
    for ty in [CType::I64, CType::U64] {
        for op in [BinOp::Xor, BinOp::Sub, BinOp::Sar] {
            let mut ir = synthetic_ir(
                "converted_call",
                vec![],
                CType::U64,
                vec![
                    Stmt::from(Call {
                        floats_named: true,
                        outputs: vec![CallOutput {
                            register: 0,
                            dest: RegRef::new(VARIABLE_BASE, 64),
                        }],
                        ..Call::to(0x1000, Convention::SysV).with_args(vec![])
                    }),
                    Stmt::ret(Expr::inferred(
                        op,
                        if op == BinOp::Sar {
                            Expr::reg(VARIABLE_BASE, 64)
                        } else {
                            Expr::bin(
                                BinOp::And,
                                Expr::reg(VARIABLE_BASE, 64),
                                Expr::number(0xffff_ffff),
                            )
                        },
                        Expr::number(match op {
                            BinOp::Xor => u64::MAX,
                            BinOp::Sar => 63,
                            _ => 166,
                        }),
                    )),
                ],
            );
            ir.types.value_types.insert(VARIABLE_BASE, ty.clone());
            let mut symbols = vlk::render::Symbols {
                functions: [(0x1000, "small_result".into())].into_iter().collect(),
                ..Default::default()
            };
            if op == BinOp::Sar {
                symbols.function_returns.insert(0x1000, CType::U64);
            }
            let printed = vlk::render::render(&ir, &[], &symbols, &[]);
            if op != BinOp::Sar || ty == CType::I64 {
                assert!(printed.contains("64_t)small_result()"), "{printed}");
            }
            let function_definition = if op == BinOp::Sar {
                "static uint64_t small_result(void) { return UINT64_MAX; }"
            } else {
                "static uint64_t small_result(void) { return 1; }"
            };
            let code = format!("{function_definition}\n{printed}");
            let expected = match op {
                BinOp::Xor => !1u64,
                BinOp::Sar => u64::MAX,
                _ => 1u64.wrapping_sub(166),
            };
            syntax::run_printed(
                &code,
                "",
                &format!("if (converted_call() != UINT64_C({expected})) __builtin_trap();"),
            );
        }
    }
}

#[test]
fn fused_memory_updates_keep_the_original_operand() {
    let mut candidates = Vec::new();
    for inline in [false, true] {
        let load = Expr::load(Expr::reg(7, 64), 4);
        let mut statements = Vec::new();
        if !inline {
            statements.push(Stmt::assign(RegRef::new(0, 64), load.clone()));
        }
        statements.extend([
            Stmt::assign(
                RegRef::new(0, 64),
                Expr::bin(
                    BinOp::And,
                    if inline { load } else { Expr::reg(0, 64) },
                    Expr::reg(6, 32),
                ),
            ),
            Stmt::assign(RegRef::new(6, 64), Expr::reg(2, 32)),
            Stmt::store(Expr::reg(7, 64), Expr::reg(0, 64), 8),
            Stmt::ret(Expr::reg(6, 32)),
        ]);
        let mut ir = synthetic_ir(
            if inline {
                "inline_update"
            } else {
                "separate_update"
            },
            vec![
                Param::new(7, "p", CType::pointer_to(CType::U64)),
                Param::new(6, "mask", CType::U32),
                Param::new(2, "replacement", CType::U32),
            ],
            CType::U32,
            statements,
        );
        let original = ir.clone();
        ir = common::optimized(ir);
        let mut candidate = printed_candidate(
            ir,
            vec![vec![REGION, 0xffff_ffff, 0xfffa], vec![REGION, 0, 1]],
        );
        candidate.ir = original;
        candidates.push(candidate);
    }
    check_candidates("memory-update-operands", candidates, Mode::Memory, &[]);
}

#[test]
fn fused_memory_updates_keep_truncation_and_memory_order() {
    let mut candidates = Vec::new();
    for inline in [false, true] {
        for intervening_store in [false, true] {
            let load = Expr::load(Expr::reg(7, 64), 8);
            let mut statements = Vec::new();
            if !inline {
                statements.push(Stmt::assign(RegRef::new(0, 64), load.clone()));
            }
            statements.push(Stmt::assign(
                RegRef::new(0, 64),
                Expr::bin(
                    BinOp::And,
                    Expr::bin(
                        BinOp::Add,
                        if inline {
                            load.clone()
                        } else {
                            Expr::reg(0, 64)
                        },
                        Expr::number(0x100000001),
                    ),
                    Expr::number(0xffff_ffff),
                ),
            ));
            if intervening_store {
                statements.push(Stmt::store(Expr::reg(7, 64), Expr::number(0), 8));
            }
            statements.extend([
                Stmt::store(Expr::reg(7, 64), Expr::reg(0, 64), 8),
                Stmt::ret(load),
            ]);
            let mut ir = synthetic_ir(
                &format!(
                    "update_{}_{}",
                    u8::from(inline),
                    u8::from(intervening_store)
                ),
                vec![Param::new(7, "p", CType::pointer_to(CType::U64))],
                CType::U64,
                statements,
            );
            let original = ir.clone();
            ir = common::optimized(ir);
            let mut candidate = printed_candidate(ir, vec![vec![REGION]]);
            candidate.ir = original;
            candidates.push(candidate);
        }
    }
    check_candidates("memory-update-truncation", candidates, Mode::Memory, &[]);
}

#[test]
fn indexed_stack_elements_share_storage_with_partial_reads() {
    let mut statements = Vec::new();
    for index in 0..10 {
        statements.push(Stmt::store(
            slot(-128 + index * 8),
            Expr::number(100 + index as u64),
            8,
        ));
    }
    let mut value = Expr::load(
        Expr::bin(
            BinOp::Add,
            slot(-128),
            Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(8)),
        ),
        8,
    );
    for offset in [-96, -80] {
        value = Expr::bin(BinOp::Xor, value, Expr::load(slot(offset), 4));
    }
    statements.push(Stmt::ret(value));
    let ir = synthetic_ir(
        "partial_elements",
        vec![Param::new(7, "index", CType::U64)],
        CType::U64,
        statements,
    );
    let candidate = printed_candidate(ir, (0..10).map(|index| vec![index]).collect());
    check_candidates(
        "partial-stack-elements",
        vec![candidate],
        Mode::Registers,
        &[],
    );
}

#[test]
fn data_page_bases_use_the_data_address() {
    let mut ir = synthetic_ir(
        "data_page",
        vec![],
        CType::U64,
        vec![Stmt::ret(Expr::address(0x100001000))],
    );
    ir.isa = Isa::AArch64;
    ir.declaration.convention = Convention::Aapcs64;
    let printed =
        vlk::render::render_with_dependencies(&ir, &[], &Default::default(), &[(0x1000019d0, 256)]);
    let code = &printed.code;
    assert!(!code.contains("0x100001000"), "{code}");
    assert!(
        printed
            .globals
            .iter()
            .any(|global| global.address == 0x1_0000_19d0),
        "{code}"
    );
    syntax::run_printed(
        &bound_globals(code, &printed.globals, 0),
        "",
        "if (data_page() != UINT64_C(0x100001000)) __builtin_trap();",
    );
}
