use super::slot_types;
use vlk_base::target::Isa;
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param};

#[test]
fn spilled_pointer_evidence_requires_the_native_width() {
    let isas = [Isa::X86_64, Isa::AArch64, Isa::I386, Isa::Arm32];
    for (isa, width) in isas.into_iter().flat_map(|isa| [(isa, 4), (isa, 8)]) {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let mut ir = FunctionIr::single_block(
            isa,
            vec![Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(vec![Expr::Load {
                        addr: Box::new(Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8))),
                        width,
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
            vlk_arch::arch::pointer_bytes(isa) == width
        );
    }
}

#[test]
fn pointer_parameters_retype_spilled_words_without_integer_uses() {
    for integer_use in [false, true] {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8));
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
                        Expr::number(7),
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
        ir.declaration.params.push(Param {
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

#[test]
fn a_slot_copied_to_a_signed_one_is_signed() {
    let slot = |offset: i64| {
        Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::AArch64), 64),
            Expr::number(offset as u64),
        )
    };
    let load = |offset| Expr::Load {
        addr: Box::new(slot(offset)),
        width: 4,
        signed: false,
    };
    let store = |offset, value| Stmt {
        at: None,
        kind: StmtKind::Store {
            addr: slot(offset),
            value,
            width: 4,
        },
    };
    let signs = |last: Expr| {
        let stmts = vec![
            store(-8, Expr::number(0xffff_ffc8)),
            store(-12, Expr::number(0xffff_ff80)),
            store(-16, Expr::number(0x8000_0000)),
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 32,
                },
                load(-8),
            ),
            store(-20, Expr::reg(VARIABLE_BASE, 32)),
            Stmt {
                at: None,
                kind: StmtKind::Ret {
                    instruction: None,
                    value: last,
                },
            },
        ];
        let ir = FunctionIr::single_block(Isa::AArch64, stmts);
        slot_types(&ir, &Frame::of(&ir), &Default::default(), &|_| None).signs
    };
    let extended = |offset| Expr::SignExtend {
        value: Box::new(load(offset)),
        width: 4,
    };
    let signed = signs(extended(-20));
    assert_eq!(signed.get(&-20), Some(&true));
    assert_eq!(signed.get(&-8), Some(&true), "copied through a register");
    assert_eq!(signed.get(&-12), Some(&true), "never read");
    assert_eq!(signed.get(&-16), None, "far below zero");
    let read = signs(Expr::bin(BinOp::Add, load(-12), load(-20)));
    assert_eq!(read.get(&-12), None, "read without a sign");
    assert_eq!(read.get(&-8), None, "copied to a slot of no known sign");
    let below = |offset| {
        Expr::choice(
            Cond::Cc,
            load(offset),
            Expr::number(0xffff_fff0),
            extended(-20),
            Expr::number(0),
        )
    };
    for slot in [-8, -12] {
        let compared = signs(below(slot));
        assert_eq!(compared.get(&slot), Some(&false), "compared without a sign");
        assert_eq!(compared.get(&-20), Some(&true));
    }
}

#[test]
fn a_slot_given_only_addresses_of_data_holds_a_pointer() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8));
    let address = Expr::address(0x4000);
    let shifted = Expr::bin(BinOp::Shr, Expr::load(slot(), 8), Expr::number(3));
    let pointer = Some(CType::pointer_to(CType::Void));
    for (stores, read, expected) in [
        (vec![address.clone()], None, pointer),
        (vec![address.clone(), Expr::number(0x4000)], None, None),
        (vec![address], Some(shifted), None),
    ] {
        let mut stmts: Vec<Stmt> = stores
            .into_iter()
            .map(|value| Stmt::store(slot(), value, 8))
            .collect();
        stmts.extend(read.map(|value| Stmt::assign(RegRef::new(VARIABLE_BASE, 64), value)));
        let ir = FunctionIr::single_block(Isa::X86_64, stmts);
        let types = slot_types(&ir, &Frame::of(&ir), &Default::default(), &|_| None).types;
        assert_eq!(types.get(&-8), expected.as_ref());
    }
}
