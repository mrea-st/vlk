use super::{Object, Source, prepare};
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::Extension;

fn object(source: Source) -> Object {
    Object {
        offset: 0,
        size: 32,
        source,
        output: false,
        defined_bits: vec![(0, 256)],
        extension: None,
    }
}

fn at(index: RegisterIndex, offset: i64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::reg(index, 64),
        Expr::number(offset as u64),
    )
}

fn load(index: RegisterIndex, offset: i64) -> Expr {
    Expr::load(at(index, offset), 8)
}

#[test]
fn indirect_addresses_use_the_copied_object_after_register_reuse() {
    let alias = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(alias, at(0, 8)),
            assign(0, Expr::number(7)),
            Stmt::ret(Expr::bin(BinOp::Add, load(alias, 8), Expr::reg(0, 64))),
        ],
    );
    ir.code.variable_registers.insert(alias, 0);
    let bindings = prepare(&mut ir, &[object(Source::Register(0))]).unwrap();
    assert_eq!(ir.code.blocks[0].stmts.len(), 3);
    assert_eq!(
        ir.code.blocks[0].stmts[0],
        assign(bindings[0].register, Expr::reg(0, 64))
    );
    let StmtKind::Ret {
        value: Expr::Bin { lhs, rhs, .. },
        ..
    } = &ir.code.blocks[0].stmts[2].kind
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
            Stmt::store(at(sp, 0), Expr::number(9), 8),
            Stmt::ret(load(alias, 24)),
        ],
    );
    let bindings = prepare(&mut ir, &[object(Source::Stack(8))]).unwrap();
    assert_eq!(ir.code.blocks[0].stmts.len(), 4);
    assert_eq!(
        ir.code.blocks[0].stmts[0],
        assign(bindings[0].register, at(sp, 8))
    );
    let StmtKind::Store { addr, .. } = &ir.code.blocks[0].stmts[2].kind else {
        panic!("{}", ir.render());
    };
    assert_eq!(addr, &Expr::reg(sp, 64));
    let StmtKind::Ret { value, .. } = &ir.code.blocks[0].stmts[3].kind else {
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
            Stmt::store(at(0, 0), Expr::number(1), 8),
            Stmt::store(at(0, 8), Expr::number(2), 8),
            Stmt::store(at(0, 16), Expr::number(3), 8),
            Stmt::store(at(0, 24), Expr::number(9), 8),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    let bindings = prepare(&mut ir, &[output]).unwrap();
    let Some(Stmt {
        kind: StmtKind::Ret { value, .. },
        ..
    }) = ir.code.blocks[0].stmts.last()
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &Expr::reg(bindings[0].register, 64));
}

#[test]
fn object_accesses_require_supported_scalar_widths() {
    for source in [
        Source::Register(0),
        Source::Stack(8),
        Source::StackAddress(8),
    ] {
        let address = match source {
            Source::Register(index) => Expr::reg(index, 64),
            Source::Stack(offset) => at(vlk_arch::arch::stack_pointer(Isa::AArch64), offset),
            Source::StackAddress(slot) => load(vlk_arch::arch::stack_pointer(Isa::AArch64), slot),
        };
        for width in [1, 2, 3, 4, 5, 6, 7, 8, 9, 16] {
            let supported = matches!(width, 1 | 2 | 4 | 8);
            let cases = [
                vec![Stmt::ret(Expr::load(address.clone(), width))],
                vec![
                    Stmt::store(address.clone(), Expr::number(7), width),
                    Stmt::ret(Expr::number(0)),
                ],
            ];
            for stmts in cases {
                let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
                let before = ir.render();
                assert_eq!(prepare(&mut ir, &[object(source)]).is_some(), supported);
                if !supported {
                    assert_eq!(ir.render(), before);
                    assert!(ir.declaration.params.is_empty());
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
        let store = Stmt::store(Expr::reg(0, 64), Expr::number(7), 8);
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(1, 64),
                Expr::number(0),
                0x20,
            )],
        );
        let mut second = Vec::new();
        if second_written {
            second.push(store.clone());
        }
        second.push(Stmt::branch(0x30));
        ir.code.blocks.extend([
            Block {
                start: 0x10,
                stmts: vec![store, Stmt::branch(0x30)],
            },
            Block {
                start: 0x20,
                stmts: second,
            },
            Block {
                start: 0x30,
                stmts: vec![Stmt::ret(Expr::reg(0, 64))],
            },
        ]);
        assert_eq!(prepare(&mut ir, &[output]).is_some(), second_written);
    }
}

fn word(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
}

fn store32(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 4)
}

fn load32(addr: Expr) -> Expr {
    Expr::load(addr, 4)
}

fn unknown_call() -> Stmt {
    Stmt::from(Call {
        target: Some(0x100),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::Aapcs32,
        )
    })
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
            Stmt::ret(load32(at(reloaded, 4))),
        ],
    );
    let mut stack = object(Source::Stack(0));
    stack.size = 8;
    stack.defined_bits = vec![(0, 64)];
    let bindings = prepare(&mut ir, &[stack]).unwrap();
    assert!(
        !ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Store { .. })),
        "{}",
        ir.render()
    );
    let Some(Stmt {
        kind: StmtKind::Ret { value, .. },
        ..
    }) = ir.code.blocks[0].stmts.last()
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &load32(at(bindings[0].register, 4)));
}

/// A callee that is given the slot reads the address there, and one that is not leaves it
/// to be read back.
#[test]
fn an_address_in_the_frame_that_something_reads_is_stored() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let reloaded = VARIABLE_BASE;
    let spill = |value| Stmt::store(at(sp, -8), value, 8);
    let call = |args| {
        let mut call = unknown_call();
        let StmtKind::Call(made) = &mut call.kind else {
            unreachable!()
        };
        made.args = Some(args);
        call
    };
    for (args, last) in [
        (vec![at(sp, -8)], ret(Expr::number(0))),
        (vec![Expr::number(1)], ret(load(reloaded, 8))),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                spill(at(7, 16)),
                call(args),
                assign(reloaded, load(sp, -8)),
                last.clone(),
            ],
        );
        let bindings = prepare(&mut ir, &[object(Source::Register(7))]).unwrap();
        let stmts = &ir.code.blocks[0].stmts;
        assert_eq!(stmts[1], spill(at(bindings[0].register, 16)));
        assert_eq!(stmts.last(), Some(&last));
    }
}

/// A store through an object leaves the addresses kept in the frame.
#[test]
fn an_address_is_read_back_after_a_store_to_the_object() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let reloaded = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(at(sp, -8), Expr::reg(7, 64), 8),
            store(at(7, 0), 1),
            assign(reloaded, load(sp, -8)),
            ret(load(reloaded, 8)),
        ],
    );
    let bindings = prepare(&mut ir, &[object(Source::Register(7))]).unwrap();
    let register = bindings[0].register;
    assert_eq!(
        ir.code.blocks[0].stmts,
        [
            assign(register, Expr::reg(7, 64)),
            store(Expr::reg(register, 64), 1),
            ret(load(register, 8)),
        ]
    );
}

/// A call with unknown arguments stays when no register holds an address
/// of an object.
#[test]
fn a_call_with_unknown_arguments_is_kept_when_no_register_holds_an_address() {
    let sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![unknown_call(), Stmt::ret(load32(at(sp, 4)))],
    );
    let mut stack = object(Source::Stack(0));
    stack.size = 8;
    stack.defined_bits = vec![(0, 64)];
    let bindings = prepare(&mut ir, &[stack]).unwrap();
    let Some(Stmt {
        kind: StmtKind::Ret { value, .. },
        ..
    }) = ir.code.blocks[0].stmts.last()
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(value, &load32(at(bindings[0].register, 4)));
}

/// A function that has its result copied or filled by another passes the address on, and
/// returns what that call returns or the address itself.
#[test]
fn a_call_takes_the_address_of_an_object_and_fills_an_output() {
    let output = Object {
        output: true,
        ..object(Source::Register(0))
    };
    let mut call = unknown_call();
    let StmtKind::Call(made) = &mut call.kind else {
        unreachable!()
    };
    made.args = Some(vec![at(0, 0), at(1, 8), Expr::number(32)]);
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call, ret(load(1, 0))]);
    let input = object(Source::Register(1));
    let bindings = prepare(&mut ir, &[output, input]).unwrap();
    let made = ir.code.blocks[0].stmts[2].call().unwrap();
    assert_eq!(
        made.args.as_deref().unwrap(),
        [
            at(bindings[0].register, 0),
            at(bindings[1].register, 8),
            Expr::number(32)
        ]
    );
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

fn store(addr: Expr, value: u64) -> Stmt {
    Stmt::store(addr, Expr::number(value), 8)
}

fn diamond(left: Stmt, right: Stmt, join: Stmt) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(1, 64),
            Expr::number(0),
            0x20,
        )],
    );
    let to_join = || Stmt::branch(0x30);
    ir.code.blocks.extend([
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
                Expr::number(255),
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
            aarch64(vec![Stmt::store(Expr::number(0x1000), Expr::reg(0, 64), 8)]),
            vec![register()],
        ),
        (
            "half the address copied",
            aarch64(vec![Stmt::assign(
                RegRef::new(VARIABLE_BASE, 32),
                Expr::reg(0, 32),
            )]),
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
            "half a spilled address read",
            arm32(vec![
                store32(at(arm_sp, -8), Expr::reg(VARIABLE_BASE, 32)),
                ret(Expr::load(at(arm_sp, -8), 2)),
            ]),
            vec![spilled()],
        ),
        (
            "an address reachable by a call",
            arm32(vec![unknown_call(), ret(Expr::number(0))]),
            vec![spilled()],
        ),
    ];
    for (case, mut ir, objects) in cases {
        let before = ir.render();
        assert!(prepare(&mut ir, &objects).is_none(), "{case}");
        assert_eq!(ir.render(), before, "{case}");
        assert!(ir.declaration.params.is_empty(), "{case}");
    }
}

/// A structure copied by words is read with its padding, which the caller's has too.
#[test]
fn the_padding_of_an_object_may_be_read_with_its_members() {
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![ret(load(0, 0))]);
    let padded = Object {
        defined_bits: vec![(0, 32), (64, 64)],
        ..object(Source::Register(0))
    };
    let bindings = prepare(&mut ir, &[padded]).unwrap();
    assert_eq!(
        ir.code.blocks[0].stmts.last(),
        Some(&ret(load(bindings[0].register, 0)))
    );
}

/// On a 32-bit target an address keeps the points where the original cut
/// it to 32 bits, so it wraps where the original did.
#[test]
fn a_narrow_address_wraps_where_the_original_did() {
    let narrow = |index: RegisterIndex, offset: i64| {
        Expr::bin(
            BinOp::Add,
            Expr::reg(index, 32),
            Expr::number(offset as u64),
        )
    };
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            store32(narrow(0, 4), Expr::number(1)),
            store32(
                Expr::bin(BinOp::Add, word(narrow(0, 8)), Expr::number(4)),
                Expr::number(2),
            ),
            store32(word(narrow(0, 16)), Expr::number(3)),
            ret(Expr::number(0)),
        ],
    );
    let mut source = object(Source::Register(0));
    source.size = 20;
    source.defined_bits = vec![(0, 160)];
    let bindings = prepare(&mut ir, &[source]).unwrap();
    let binding = bindings[0].register;
    let addresses: Vec<_> = ir.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, .. } => Some(addr.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(
        addresses,
        vec![
            at(binding, 4),
            Expr::bin(BinOp::Add, word(at(binding, 8)), Expr::number(4)),
            word(at(binding, 16)),
        ],
        "{}",
        ir.render()
    );
}

/// A caller extends a narrow value to the word it passes it in, at the end
/// of the word on a big-endian target.
#[test]
fn a_narrow_stack_value_read_as_its_whole_word_is_read_and_extended() {
    let sp = vlk_arch::arch::stack_pointer(Isa::RiscV64);
    for start in [8, 12] {
        let narrow = |extension| Object {
            size: 4,
            defined_bits: vec![(0, 32)],
            extension,
            ..object(Source::Stack(start))
        };
        let function = || FunctionIr::single_block(Isa::RiscV64, vec![Stmt::ret(load(sp, 8))]);
        assert!(prepare(&mut function(), &[narrow(None)]).is_none());
        let mut ir = function();
        let extension = Extension {
            bits: 32,
            width: 64,
            signed: true,
        };
        let bindings = prepare(&mut ir, &[narrow(Some(extension))]).unwrap();
        let Some(Stmt {
            kind:
                StmtKind::Ret {
                    value:
                        Expr::Load {
                            addr,
                            width: 4,
                            signed: true,
                        },
                    ..
                },
            ..
        }) = ir.code.blocks[0].stmts.last()
        else {
            panic!("{}", ir.render());
        };
        assert_eq!(addr.as_ref(), &Expr::reg(bindings[0].register, 64));
    }
}

/// `base` with an index of eight-byte elements and `offset` added.
fn indexed(base: RegisterIndex, offset: i64) -> Expr {
    let index = Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(3));
    Expr::bin(BinOp::Add, at(base, offset), index)
}

#[test]
fn an_address_that_is_not_followed_lies_in_the_object_it_can_only_be_in() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let read = |addr: Expr| Stmt::ret(Expr::load(addr, 8));
    let keep = |addr: Expr| assign(VARIABLE_BASE + 1, addr);
    let own = || Stmt::store(indexed(sp, -32), Expr::number(1), 8);
    // The objects, their starts on the stack, what the function does, and the object the
    // address in its last statement is in.
    for (name, starts, stmts, expected) in [
        (
            "an index",
            vec![8],
            vec![read(indexed(sp, 8))],
            Some(Some(0)),
        ),
        (
            "an element before",
            vec![8],
            vec![read(indexed(sp, 0))],
            Some(Some(0)),
        ),
        (
            "the second",
            vec![8, 40],
            vec![read(indexed(sp, 40))],
            Some(Some(1)),
        ),
        (
            "inside the first of two",
            vec![8, 40],
            vec![read(indexed(sp, 16))],
            None,
        ),
        (
            "its own",
            vec![8],
            vec![own(), read(indexed(sp, -32))],
            Some(None),
        ),
        (
            "its own end or an element before",
            vec![8],
            vec![own(), read(indexed(sp, 0))],
            None,
        ),
        ("an address", vec![8], vec![keep(at(sp, 16))], Some(Some(0))),
        ("the end", vec![8], vec![keep(at(sp, 40))], Some(Some(0))),
        (
            "the start of the second",
            vec![8, 40],
            vec![keep(at(sp, 40))],
            Some(Some(1)),
        ),
        (
            "the end of the first or the start of the second",
            vec![8, 40],
            vec![keep(at(sp, 8)), keep(at(sp, 40))],
            None,
        ),
        (
            "the end of its own or the start",
            vec![0],
            vec![own(), keep(at(sp, 0))],
            None,
        ),
        ("the start", vec![0], vec![keep(at(sp, 0))], Some(Some(0))),
    ] {
        let objects: Vec<_> = starts
            .iter()
            .map(|&start| object(Source::Stack(start)))
            .collect();
        let arrays = vec![Some(vec![0]); objects.len()];
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        let bindings = super::hold(&mut ir, &objects, &arrays);
        let found = bindings.map(|bindings| {
            let last = ir.code.blocks[0].stmts.last().unwrap();
            let mut read = std::collections::BTreeSet::new();
            vlk_ir::ir::visit::for_each_read(last, |register| {
                read.insert(register);
            });
            bindings
                .iter()
                .position(|binding| read.contains(&binding.register))
        });
        assert_eq!(found, expected, "{name}: {}", ir.render());
    }
}

#[test]
fn no_memory_the_function_indexes_ends_at_an_object_above_a_saved_register() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    for (saved, found) in [(vec![], false), (vec![-8], true), (vec![-16], false)] {
        let own = Stmt::store(indexed(sp, -32), Expr::number(1), 8);
        let start = assign(VARIABLE_BASE + 1, at(sp, 0));
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![own, start]);
        ir.frame.saved_slots = saved;
        let objects = [object(Source::Stack(0))];
        let bindings = super::hold(&mut ir, &objects, &[Some(vec![0])]);
        assert_eq!(bindings.is_some(), found, "{}", ir.render());
    }
}

#[test]
fn an_address_passed_on_the_stack_is_read_from_its_variable() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let index = Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(3));
    let element = |start: Expr| Expr::load(Expr::bin(BinOp::Add, start, index.clone()), 8);
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(element(load(sp, 8)))]);
    let object = object(Source::StackAddress(8));
    let bindings = super::hold(&mut ir, &[object], &[Some(vec![0])]).unwrap();
    let held = Expr::reg(bindings[0].register, 64);
    assert_eq!(
        ir.code.blocks[0].stmts,
        [
            assign(bindings[0].register, load(sp, 8)),
            Stmt::ret(element(held))
        ]
    );
}

#[test]
fn registers_are_stored_as_the_caller_left_them() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let words = [(7, -16, 8), (6, -8, 8)];
    let first = || Stmt::store(at(sp, -16), Expr::reg(7, 64), 8);
    let second = || Stmt::store(at(sp, -8), Expr::reg(6, 64), 8);
    for (stmts, expected) in [
        (vec![second(), first()], Some(vec![0, 1])),
        (vec![first()], None),
        (vec![first(), assign(6, Expr::number(1)), second()], None),
        (
            vec![
                Stmt::store(at(sp, -12), Expr::number(1), 8),
                first(),
                second(),
            ],
            None,
        ),
        (vec![first(), unknown_call(), second()], None),
    ] {
        let mut stmts = stmts;
        stmts.push(Stmt::ret(Expr::number(0)));
        let ir = FunctionIr::single_block(Isa::X86_64, stmts);
        assert_eq!(
            super::entry_stores(&ir, &words),
            expected,
            "{}",
            ir.render()
        );
    }
}
