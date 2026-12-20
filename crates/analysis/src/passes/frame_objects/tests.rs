use super::layout;
use vlk_base::target::Isa;
use vlk_ir::ir::{ArgumentReach, BinOp, Expr, FunctionIr, Stmt};

const SP: u16 = 31;

fn slot(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(offset as u64))
}

fn store(offset: i64, width: u8) -> Stmt {
    Stmt::Store {
        addr: slot(offset),
        value: Expr::Const(0),
        width,
        at: None,
    }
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
    let call = Stmt::Call {
        at: Some(0x200),
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x100),
        through: None,
        convention: vlk_types::types::Convention::Aapcs64,
        args: Some(vec![slot(-16), Expr::Const(0), Expr::Const(bytes as u64)]),
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
    };
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, 1),
            call,
            store(-16, 1),
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    let named = |stmt: &Stmt| {
        matches!(
            stmt,
            Stmt::Call {
                target: Some(0x100),
                ..
            }
        )
        .then(|| "memset".to_owned())
    };
    layout(&ir, vec![Some(0)], &[], &named)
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
