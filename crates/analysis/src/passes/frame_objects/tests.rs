use super::ArgumentReach;
use super::layout;
use crate::passes::frame_slots::displacements;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};

const SP: u16 = 31;

fn slot(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(offset as u64))
}

fn store(offset: i64, width: u8) -> Stmt {
    Stmt::store(slot(offset), Expr::Const(0), width)
}

/// `memset(sp - 16, 0, n)` with a byte stored at `sp - 8`: the bytes the
/// call writes make one object of the slots inside them, and no more.
#[test]
fn a_buffer_a_call_fills_holds_the_slots_inside_it() {
    for (bytes, enclosing) in [(16, Some(&-16)), (8, None)] {
        let layout = filled(bytes);
        assert_eq!(layout.objects[&-16].size, bytes);
        assert_eq!(layout.enclosing.get(&-8), enclosing);
    }
}

/// The placement records the outer objects, and the bytes the call reaches
/// through its buffer whether or not they make one object.
#[test]
fn the_placement_holds_the_outer_objects_and_the_reach_of_the_call() {
    let reach = |bytes| ArgumentReach {
        at: 0x200,
        argument: 0,
        bytes,
    };
    let placement = filled(16).placement();
    assert_eq!(placement.objects, vec![(-16, 16)]);
    assert_eq!(placement.reaches, vec![reach(16)]);
    let placement = filled(8).placement();
    assert_eq!(placement.objects, vec![(-16, 8), (-8, 1)]);
    assert_eq!(placement.reaches, vec![reach(8)]);
}

fn filled(bytes: i64) -> super::Layout {
    let call = Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(vec![slot(-16), Expr::Const(0), Expr::Const(bytes as u64)]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![store(-8, 1), call, store(-16, 1), Stmt::ret(Expr::Const(0))],
    );
    let named = |stmt: &Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Call(Call {
                target: Some(0x100),
                ..
            })
        )
        .then(|| "memset".to_owned())
    };
    layout(&ir, displacements(&ir), &named)
}

#[test]
fn a_pointer_takes_the_bytes_of_the_targets_addresses() {
    use vlk_types::types::CType;
    let pointer = CType::pointer_to(CType::Named("const char".into()));
    for (isa, bytes) in [(Isa::X86_64, 8), (Isa::Mips32, 4), (Isa::I386, 4)] {
        assert_eq!(super::scalar_storage_size(&pointer, isa), Some(bytes));
    }
    assert_eq!(
        super::scalar_storage_size(&CType::Named("double".into()), Isa::Mips32),
        Some(8)
    );
}

/// `sp - 24` is kept in `sp - 40` and loaded back, and 4 bytes written `offset` past it.
/// The slots at `sp - 24`, `sp - 20` and `sp - 16` are written by name too, the last of
/// them an object whose address is taken.
fn through_a_kept_address(offset: Expr) -> super::Layout {
    let pointer = Expr::reg(8, 64);
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-24, 4),
            store(-20, 4),
            store(-16, 8),
            Stmt::store(slot(-48), slot(-16), 8),
            Stmt::store(slot(-40), slot(-24), 8),
            Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: 8,
                    width: 64,
                },
                Expr::Load {
                    addr: Box::new(slot(-40)),
                    width: 8,
                    signed: false,
                },
            ),
            Stmt::store(Expr::bin(BinOp::Add, pointer, offset), Expr::Const(7), 4),
            Stmt::ret(Expr::Const(0)),
        ],
    );
    layout(&ir, displacements(&ir), &|_| None)
}

#[test]
fn the_slots_reached_from_a_kept_address_are_one_object() {
    let objects = |offset| {
        let mut objects = through_a_kept_address(offset).placement().objects;
        assert_eq!(objects.drain(..2).collect::<Vec<_>>(), [(-48, 8), (-40, 8)]);
        objects
    };
    assert_eq!(objects(Expr::Const(0)), [(-24, 4), (-20, 4), (-16, 16)]);
    assert_eq!(objects(Expr::Const(4)), [(-24, 8), (-16, 16)]);
    assert_eq!(objects(Expr::Const(8)), [(-24, 24)]);
    assert_eq!(objects(Expr::reg(1, 64)), [(-24, 8), (-16, 16)]);
}

/// Two words stored below a saved register and read at once through a copy of the
/// first one's address: one object, or the scalar the debug information declares
/// there. The first word alone keeps its own storage.
#[test]
fn an_address_that_reaches_the_next_slot_makes_one_object_of_both() {
    use vlk_types::types::{CType, DebugLocal};
    let pointer = vlk_ir::ir::RegRef {
        index: 8,
        width: 64,
    };
    for (second, declared, (width, size)) in [
        (true, false, (4, 8)),
        (true, true, (8, 0)),
        (false, false, (4, 0)),
    ] {
        let mut stmts = vec![Stmt::assign(pointer, slot(-24)), store(-24, 4)];
        if second {
            stmts.push(store(-20, 4));
        }
        stmts.push(Stmt::ret(Expr::Load {
            addr: Box::new(Expr::reg(8, 64)),
            width: 8,
            signed: false,
        }));
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.saved_slots = vec![-16];
        if declared {
            ir.debug_locals.push(DebugLocal {
                name: "sample".into(),
                ty: CType::int(8, false),
                slot: -24,
                size: 8,
            });
        }
        let layout = layout(&ir, displacements(&ir), &|_| None);
        let object = &layout.objects[&-24];
        assert_eq!((object.width, object.size), (width, size));
        assert_eq!(layout.enclosing.get(&-20), second.then_some(&-24));
    }
}
