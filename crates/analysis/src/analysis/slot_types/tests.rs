use super::slot_types;
use vlk_base::target::Isa;
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param};

#[test]
fn spilled_pointer_evidence_requires_the_native_width() {
    for isa in [Isa::X86_64, Isa::AArch64, Isa::I386, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let mut ir = FunctionIr::single_block(
            isa,
            vec![Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(vec![Expr::Load {
                        addr: Box::new(Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::Const(8))),
                        width: 8,
                        signed: false,
                    }]),
                    clobbers: Some(Default::default()),
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        Convention::of(isa, vlk_base::target::Format::Elf, false),
                    )
                }),
            }],
        );
        ir.callee_mut(0x1000).arguments = Some(vec![CType::pointer_to(CType::Void)]);
        let types = slot_types(&ir, &Frame::of(&ir), &Default::default(), &|_| None).types;
        assert_eq!(
            types.contains_key(&-8),
            vlk_arch::arch::pointer_bytes(isa) == 8
        );
    }
}

#[test]
fn pointer_parameters_retype_spilled_words_without_integer_uses() {
    for integer_use in [false, true] {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::Const(8));
        let mut stmts = vec![
            Stmt::store(slot.clone(), Expr::reg(7, 64), 8),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(vec![
                        Expr::Load {
                            addr: Box::new(slot.clone()),
                            width: 8,
                            signed: false,
                        },
                        Expr::Const(7),
                    ]),
                    clobbers: Some(Default::default()),
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::GoAmd64)
                }),
            },
        ];
        if integer_use {
            stmts.push(Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                Expr::Load {
                    addr: Box::new(slot),
                    width: 8,
                    signed: false,
                },
            ));
        }
        let mut ir = FunctionIr::single_block(isa, stmts);
        ir.params.push(Param {
            index: 7,
            name: "word".to_owned(),
            ty: CType::U64,
        });
        ir.callee_mut(0x1000).arguments = Some(vec![CType::pointer_to(CType::Void)]);
        let types = slot_types(&ir, &Frame::of(&ir), &Default::default(), &|_| None).types;
        assert_eq!(
            types.get(&-8).is_some_and(CType::is_pointer),
            !integer_use,
            "integer use: {integer_use}, inferred type: {:?}",
            types.get(&-8)
        );
    }
}
