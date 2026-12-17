use super::{Object, Source, prepare};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};

fn object(source: Source) -> Object {
    Object {
        offset: 0,
        size: 32,
        source,
        output: false,
        defined_bits: vec![(0, 256)],
    }
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn at(index: u16, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(index, 64), Expr::Const(offset as u64))
}

fn load(index: u16, offset: i64) -> Expr {
    Expr::Load {
        addr: Box::new(at(index, offset)),
        width: 8,
        signed: false,
    }
}

#[test]
fn indirect_addresses_use_the_copied_object_after_register_reuse() {
    let alias = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(alias, at(0, 8)),
            assign(0, Expr::Const(7)),
            Stmt::Ret {
                value: Expr::bin(BinOp::Add, load(alias, 8), Expr::reg(0, 64)),
                at: None,
            },
        ],
    );
    ir.variable_registers.insert(alias, 0);
    let bindings = prepare(&mut ir, &[object(Source::Register(0))]).unwrap();
    assert_eq!(ir.blocks[0].stmts.len(), 3);
    assert_eq!(
        ir.blocks[0].stmts[0],
        assign(bindings[0].register, Expr::reg(0, 64))
    );
    let Stmt::Ret {
        value: Expr::Bin { lhs, rhs, .. },
        ..
    } = &ir.blocks[0].stmts[2]
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(lhs.as_ref(), &load(bindings[0].register, 16));
    assert_eq!(rhs.as_ref(), &Expr::reg(0, 64));
}

#[test]
fn stack_object_aliases_keep_entry_offsets_across_stack_adjustments() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let alias = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(alias, at(sp, 8)),
            assign(sp, at(sp, -16)),
            Stmt::Store {
                addr: at(sp, 0),
                value: Expr::Const(9),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: load(alias, 24),
                at: None,
            },
        ],
    );
    let bindings = prepare(&mut ir, &[object(Source::Stack(8))]).unwrap();
    assert_eq!(ir.blocks[0].stmts.len(), 4);
    assert_eq!(
        ir.blocks[0].stmts[0],
        assign(bindings[0].register, at(sp, 8))
    );
    let Stmt::Store { addr, .. } = &ir.blocks[0].stmts[2] else {
        panic!("{}", ir.render());
    };
    assert_eq!(addr, &Expr::reg(sp, 64));
    let Stmt::Ret { value, .. } = &ir.blocks[0].stmts[3] else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &load(bindings[0].register, 24));
}

#[test]
fn only_an_output_objects_unmodified_address_may_be_a_return_echo() {
    let mut output = object(Source::Register(0));
    output.output = true;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Store {
                addr: at(0, 0),
                value: Expr::Const(1),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: at(0, 8),
                value: Expr::Const(2),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: at(0, 16),
                value: Expr::Const(3),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: at(0, 24),
                value: Expr::Const(9),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    let bindings = prepare(&mut ir, &[output]).unwrap();
    let Some(Stmt::Ret { value, .. }) = ir.blocks[0].stmts.last() else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &Expr::reg(bindings[0].register, 64));
}

#[test]
fn object_accesses_require_supported_scalar_widths() {
    for source in [Source::Register(0), Source::Stack(8)] {
        let address = match source {
            Source::Register(index) => Expr::reg(index, 64),
            Source::Stack(offset) => at(vlk_arch::arch::stack_pointer(Isa::AArch64), offset),
        };
        for width in [1, 2, 3, 4, 5, 6, 7, 8, 9, 16] {
            let supported = matches!(width, 1 | 2 | 4 | 8);
            let cases = [
                vec![Stmt::Ret {
                    value: Expr::Load {
                        addr: Box::new(address.clone()),
                        width,
                        signed: false,
                    },
                    at: None,
                }],
                vec![
                    Stmt::Store {
                        addr: address.clone(),
                        value: Expr::Const(7),
                        width,
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::Const(0),
                        at: None,
                    },
                ],
            ];
            for stmts in cases {
                let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
                let before = ir.render();
                assert_eq!(prepare(&mut ir, &[object(source)]).is_some(), supported);
                if !supported {
                    assert_eq!(ir.render(), before);
                    assert!(ir.params.is_empty());
                }
            }
        }
    }
}

#[test]
fn output_initialization_intersects_both_sides_of_a_diamond() {
    for second_written in [false, true] {
        let mut output = object(Source::Register(0));
        output.output = true;
        output.size = 8;
        output.defined_bits = vec![(0, 64)];
        let store = Stmt::Store {
            addr: Expr::reg(0, 64),
            value: Expr::Const(7),
            width: 8,
            at: None,
        };
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(1, 64),
                rhs: Expr::Const(0),
                target: 0x20,
                at: None,
            }],
        );
        let mut second = Vec::new();
        if second_written {
            second.push(store.clone());
        }
        second.push(Stmt::Br {
            target: Some(0x30),
            at: None,
        });
        ir.blocks.extend([
            Block {
                start: 0x10,
                stmts: vec![
                    store,
                    Stmt::Br {
                        target: Some(0x30),
                        at: None,
                    },
                ],
            },
            Block {
                start: 0x20,
                stmts: second,
            },
            Block {
                start: 0x30,
                stmts: vec![Stmt::Ret {
                    value: Expr::reg(0, 64),
                    at: None,
                }],
            },
        ]);
        assert_eq!(prepare(&mut ir, &[output]).is_some(), second_written);
    }
}

fn word(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff))
}

fn store32(addr: Expr, value: Expr) -> Stmt {
    Stmt::Store {
        addr,
        value,
        width: 4,
        at: None,
    }
}

fn load32(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    }
}

fn unknown_call() -> Stmt {
    Stmt::Call {
        at: None,
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x100),
        through: None,
        convention: vlk_types::types::Convention::Aapcs32,
        args: None,
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
    }
}

/// An address on a 32-bit target, masked to its word, spilled to the frame
/// and reloaded: the spill goes and the reload reads through the binding.
#[test]
fn a_spilled_word_address_reloads_as_the_object() {
    let sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
    let alias = VARIABLE_BASE;
    let reloaded = VARIABLE_BASE + 1;
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            assign(alias, word(at(sp, 0))),
            store32(at(sp, -8), Expr::reg(alias, 32)),
            assign(reloaded, load32(at(sp, -8))),
            Stmt::Ret {
                value: load32(at(reloaded, 4)),
                at: None,
            },
        ],
    );
    let mut stack = object(Source::Stack(0));
    stack.size = 8;
    stack.defined_bits = vec![(0, 64)];
    let bindings = prepare(&mut ir, &[stack]).unwrap();
    assert!(
        !ir.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Store { .. })),
        "{}",
        ir.render()
    );
    let Some(Stmt::Ret { value, .. }) = ir.blocks[0].stmts.last() else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &load32(at(bindings[0].register, 4)));
}

/// A call with unknown arguments stays when no register holds an address
/// of an object.
#[test]
fn a_call_with_unknown_arguments_is_kept_when_no_register_holds_an_address() {
    let sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            unknown_call(),
            Stmt::Ret {
                value: load32(at(sp, 4)),
                at: None,
            },
        ],
    );
    let mut stack = object(Source::Stack(0));
    stack.size = 8;
    stack.defined_bits = vec![(0, 64)];
    let bindings = prepare(&mut ir, &[stack]).unwrap();
    let Some(Stmt::Ret { value, .. }) = ir.blocks[0].stmts.last() else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &load32(at(bindings[0].register, 4)));
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { value, at: None }
}

fn store(addr: Expr, value: u64) -> Stmt {
    Stmt::Store {
        addr,
        value: Expr::Const(value),
        width: 8,
        at: None,
    }
}

fn diamond(left: Stmt, right: Stmt, join: Stmt) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![Stmt::Brif {
            cond: vlk_ir::ir::Cond::Eq,
            lhs: Expr::reg(1, 64),
            rhs: Expr::Const(0),
            target: 0x20,
            at: None,
        }],
    );
    let to_join = || Stmt::Br {
        target: Some(0x30),
        at: None,
    };
    ir.blocks.extend([
        Block {
            start: 0x10,
            stmts: vec![left, to_join()],
        },
        Block {
            start: 0x20,
            stmts: vec![right, to_join()],
        },
        Block {
            start: 0x30,
            stmts: vec![join],
        },
    ]);
    ir
}

#[test]
fn unsupported_object_uses_are_rejected_without_changing_the_ir() {
    let aarch64 = |stmts| FunctionIr::single_block(Isa::AArch64, stmts);
    let x86_sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let arm_sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
    let arm32 = |tail: Vec<Stmt>| {
        let mut stmts = vec![assign(VARIABLE_BASE, word(at(arm_sp, 0)))];
        stmts.extend(tail);
        FunctionIr::single_block(Isa::Arm32, stmts)
    };
    let register = || object(Source::Register(0));
    let output = || Object {
        output: true,
        ..register()
    };
    let padded = Object {
        defined_bits: vec![(0, 32), (64, 64)],
        ..register()
    };
    let spilled = || Object {
        size: 8,
        defined_bits: vec![(0, 64)],
        ..object(Source::Stack(0))
    };
    let cases = [
        (
            "the address returned",
            aarch64(vec![ret(Expr::reg(0, 64))]),
            vec![register()],
        ),
        (
            "the address masked",
            aarch64(vec![ret(Expr::bin(
                BinOp::And,
                Expr::reg(0, 64),
                Expr::Const(255),
            ))]),
            vec![register()],
        ),
        (
            "a read past the end",
            aarch64(vec![ret(load(0, 25))]),
            vec![register()],
        ),
        (
            "a read before the start",
            aarch64(vec![ret(load(0, -1))]),
            vec![register()],
        ),
        (
            "the address stored",
            aarch64(vec![Stmt::Store {
                addr: Expr::Const(0x1000),
                value: Expr::reg(0, 64),
                width: 8,
                at: None,
            }]),
            vec![register()],
        ),
        (
            "half the address copied",
            aarch64(vec![Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 32,
                },
                value: Expr::reg(0, 32),
                at: None,
            }]),
            vec![register()],
        ),
        (
            "different origins read at a join",
            diamond(
                assign(VARIABLE_BASE, at(0, 8)),
                assign(VARIABLE_BASE, at(0, 16)),
                ret(load(VARIABLE_BASE, 0)),
            ),
            vec![register()],
        ),
        (
            "a read across a stack object's start",
            FunctionIr::single_block(Isa::X86_64, vec![ret(load(x86_sp, 4))]),
            vec![object(Source::Stack(8))],
        ),
        (
            "overlapping stack objects",
            FunctionIr::single_block(Isa::X86_64, vec![ret(load(x86_sp, 4))]),
            vec![object(Source::Stack(8)), object(Source::Stack(16))],
        ),
        (
            "an output written on one path",
            aarch64(vec![store(at(0, 0), 1), ret(Expr::reg(0, 64))]),
            vec![output()],
        ),
        (
            "an output read before it is written",
            aarch64(vec![
                assign(VARIABLE_BASE, load(0, 0)),
                store(at(0, 0), 1),
                store(at(0, 8), 2),
                store(at(0, 16), 3),
                store(at(0, 24), 4),
                ret(Expr::reg(0, 64)),
            ]),
            vec![output()],
        ),
        (
            "an input padding read",
            aarch64(vec![ret(load(0, 0))]),
            vec![padded],
        ),
        (
            "half a spilled address read",
            arm32(vec![
                store32(at(arm_sp, -8), Expr::reg(VARIABLE_BASE, 32)),
                ret(Expr::Load {
                    addr: Box::new(at(arm_sp, -8)),
                    width: 2,
                    signed: false,
                }),
            ]),
            vec![spilled()],
        ),
        (
            "an address reachable by a call",
            arm32(vec![unknown_call(), ret(Expr::Const(0))]),
            vec![spilled()],
        ),
    ];
    for (case, mut ir, objects) in cases {
        let before = ir.render();
        assert!(prepare(&mut ir, &objects).is_none(), "{case}");
        assert_eq!(ir.render(), before, "{case}");
        assert!(ir.params.is_empty(), "{case}");
    }
}

/// On a 32-bit target an address keeps the points where the original cut
/// it to 32 bits, so it wraps where the original did.
#[test]
fn a_narrow_address_wraps_where_the_original_did() {
    let narrow = |index: u16, offset: i64| {
        Expr::bin(BinOp::Add, Expr::reg(index, 32), Expr::Const(offset as u64))
    };
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            store32(narrow(0, 4), Expr::Const(1)),
            store32(
                Expr::bin(BinOp::Add, word(narrow(0, 8)), Expr::Const(4)),
                Expr::Const(2),
            ),
            store32(word(narrow(0, 16)), Expr::Const(3)),
            ret(Expr::Const(0)),
        ],
    );
    let mut source = object(Source::Register(0));
    source.size = 20;
    source.defined_bits = vec![(0, 160)];
    let bindings = prepare(&mut ir, &[source]).unwrap();
    let binding = bindings[0].register;
    let addresses: Vec<_> = ir.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match stmt {
            Stmt::Store { addr, .. } => Some(addr.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(
        addresses,
        vec![
            at(binding, 4),
            Expr::bin(BinOp::Add, word(at(binding, 8)), Expr::Const(4)),
            word(at(binding, 16)),
        ],
        "{}",
        ir.render()
    );
}
