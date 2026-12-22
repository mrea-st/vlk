use super::drop_unreached;
use vlk_ir::ir::{Block, Expr, Stmt};

fn call() -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(0x4),
    }
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn ret() -> Stmt {
    Stmt::Ret {
        value: Expr::Const(0),
        at: None,
    }
}

#[test]
fn code_after_a_trap_goes_while_a_landing_pad_a_call_unwinds_to_stays() {
    // f() unwinding to 0x30; trap; 0x20 follows the trap and no edge reaches it.
    let mut blocks = vec![
        block(0, vec![call(), Stmt::Trap { at: None }]),
        block(
            0x20,
            vec![Stmt::Br {
                target: Some(0x40),
                at: None,
            }],
        ),
        block(0x30, vec![ret()]),
        block(0x40, vec![ret()]),
    ];
    let landing_pads = vec![(0x30, vec![(0x0, 0x10)])];
    drop_unreached(&mut blocks, &landing_pads);
    let starts: Vec<u64> = blocks.iter().map(|block| block.start).collect();
    assert_eq!(starts, [0, 0x30]);
}

#[test]
fn an_unused_read_of_a_constant_table_goes_through_a_32_bit_address_too() {
    use super::drop_dead_constant_reads;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, FunctionIr, VARIABLE_BASE};
    use vlk_loader::loader::{Image, Section};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x20]);
    image.sections[0].size = 0x10;
    let section = |name: &str, vaddr, read_only| Section {
        name: name.to_owned(),
        vaddr,
        size: 0x10,
        file_offset: Some(0x10),
        file_size: 0x10,
        executable: false,
        loaded: true,
        read_only,
    };
    image.sections.push(section(".rodata", 0x2000, true));
    image.sections.push(section(".data", 0x3000, false));
    let read = |base: Expr| {
        let index = Expr::bin(BinOp::Shl, Expr::reg(4, 64), Expr::Const(2));
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            value: Expr::Load {
                addr: Box::new(Expr::Bin {
                    op: BinOp::And,
                    lhs: Box::new(Expr::bin(BinOp::Add, base, index)),
                    rhs: Box::new(Expr::Const(0xffff_ffff)),
                }),
                width: 4,
                signed: false,
            },
            at: None,
        }
    };
    let used = Stmt::Ret {
        value: Expr::reg(VARIABLE_BASE, 64),
        at: None,
    };
    for (name, base, last, kept) in [
        ("an unused table entry", Expr::Const(0x2000), ret(), 1),
        ("a used table entry", Expr::Const(0x2000), used, 2),
        ("data the program writes", Expr::Const(0x3000), ret(), 2),
        ("an unknown address", Expr::reg(5, 64), ret(), 2),
    ] {
        let mut ir = FunctionIr::single_block(Isa::Mips32, vec![read(base), last]);
        drop_dead_constant_reads(&mut ir, &image);
        assert_eq!(ir.blocks[0].stmts.len(), kept, "{name}");
    }
}
