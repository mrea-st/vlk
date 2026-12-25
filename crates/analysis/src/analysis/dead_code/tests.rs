use super::drop_unreached;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};

fn call() -> Stmt {
    Stmt {
        at: Some(0x4),
        kind: StmtKind::Call(
            Call::to(0x1000, vlk_types::types::Convention::SysV).with_args(vec![]),
        ),
    }
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn ret() -> Stmt {
    Stmt::ret(Expr::number(0))
}

#[test]
fn code_after_a_trap_goes_while_a_landing_pad_a_call_unwinds_to_stays() {
    // f() unwinding to 0x30; trap; 0x20 follows the trap and no edge reaches it.
    let mut blocks = vec![
        block(0, vec![call(), Stmt::trap()]),
        block(0x20, vec![Stmt::branch(0x40)]),
        block(0x30, vec![ret()]),
        block(0x40, vec![ret()]),
    ];
    let landing_pads = vec![(0x30, vec![(0x0, 0x10)])];
    drop_unreached(&mut blocks, &landing_pads);
    let starts: Vec<u64> = blocks.iter().map(|block| block.start).collect();
    assert_eq!(starts, [0, 0x30]);
}

#[test]
fn a_block_cut_off_goes_unless_an_unknown_case_may_lead_there() {
    use super::drop_folded_away;
    use vlk_ir::ir::cfg::Cfg;
    use vlk_ir::ir::{Cond, FunctionIr};
    let image = vlk_loader::loader::Image::from_code(vlk_base::target::Isa::AArch64, 0, Vec::new());
    // 0 goes to 0x10 or 0x20, 0x20 to 0x30 or 0x40, and 0x40 to 0x30 or 0x50.
    let branch = |target| Stmt::brif(Cond::Eq, Expr::reg(1, 64), Expr::number(0), target);
    for (open, left) in [
        (false, &[0, 0x20, 0x30, 0x40][..]),
        (true, &[0, 0x20, 0x30, 0x40, 0x50]),
    ] {
        let switch = Stmt::from(StmtKind::Switch {
            index: Expr::reg(2, 64),
            width: 64,
            cases: vec![(0, 0x30), (1, 0x40)],
            default: None,
            open,
        });
        let mut ir = FunctionIr::single_block(vlk_base::target::Isa::AArch64, Vec::new());
        ir.code.blocks = vec![
            block(0, vec![branch(0x20)]),
            block(0x10, vec![ret()]),
            block(0x20, vec![switch]),
            block(0x30, vec![ret()]),
            block(0x40, vec![branch(0x30)]),
            block(0x50, vec![ret()]),
        ];
        let before = Cfg::of(&ir);
        ir.code.blocks[0].stmts = vec![Stmt::branch(0x20)];
        ir.code.blocks[4].stmts = vec![Stmt::branch(0x30)];
        assert!(drop_folded_away(&mut ir, &image, &before));
        let starts: Vec<u64> = ir.code.blocks.iter().map(|block| block.start).collect();
        assert_eq!(starts, left, "open: {open}");
    }
}

#[test]
fn a_block_only_an_unknown_jump_led_to_goes_with_the_jump() {
    use super::drop_folded_away;
    use vlk_base::target::Isa;
    use vlk_ir::ir::FunctionIr;
    use vlk_ir::ir::cfg::Cfg;
    let image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    for (jump, left) in [
        (Stmt::jump(Expr::reg(1, 64)), &[0, 0x10, 0x30, 0x40][..]),
        (Stmt::branch(0x10), &[0, 0x10, 0x20, 0x30, 0x40]),
    ] {
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        // The landing pad at 0x30 goes on to 0x40.
        ir.code.blocks = vec![
            block(0, vec![jump]),
            block(0x10, vec![ret()]),
            block(0x20, vec![Stmt::branch(0x10)]),
            block(0x30, vec![Stmt::branch(0x40)]),
            block(0x40, vec![ret()]),
        ];
        ir.code.landing_pads = vec![(0x30, vec![(0x100, 0x110)])];
        let before = Cfg::of(&ir);
        ir.code.blocks[0].stmts = vec![Stmt::branch(0x10)];
        drop_folded_away(&mut ir, &image, &before);
        let starts: Vec<u64> = ir.code.blocks.iter().map(|block| block.start).collect();
        assert_eq!(starts, left);
    }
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
        let index = Expr::bin(BinOp::Shl, Expr::reg(4, 64), Expr::number(2));
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            Expr::Load {
                addr: Box::new(Expr::unfolded(
                    BinOp::And,
                    Expr::bin(BinOp::Add, base, index),
                    Expr::number(0xffff_ffff),
                )),
                width: 4,
                signed: false,
            },
        )
    };
    let used = Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
    let unknown = |value| Expr::literal(value, vlk_ir::ir::Origin::Unknown);
    let beside = |offset| Expr::bin(BinOp::Add, Expr::reg(5, 64), offset);
    for (name, base, last, kept) in [
        ("an unused table entry", Expr::address(0x2000), ret(), 1),
        ("a used table entry", Expr::address(0x2000), used, 2),
        ("data the program writes", Expr::address(0x3000), ret(), 2),
        ("an unknown address", Expr::reg(5, 64), ret(), 2),
        ("a scaled index into a table", unknown(0x2000), ret(), 1),
        (
            "a table entry past an offset",
            beside(Expr::address(0x2000)),
            ret(),
            1,
        ),
        (
            "a register of a device",
            beside(Expr::number(0x2000)),
            ret(),
            2,
        ),
        (
            "perhaps a register of a device",
            beside(unknown(0x2000)),
            ret(),
            2,
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::Mips32, vec![read(base), last]);
        drop_dead_constant_reads(&mut ir, &image);
        assert_eq!(ir.code.blocks[0].stmts.len(), kept, "{name}");
    }
}

#[test]
fn an_unused_read_goes_where_a_register_holds_the_scaled_index() {
    use super::drop_dead_constant_reads;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, FunctionIr, Origin, VARIABLE_BASE};
    use vlk_loader::loader::{Image, Section};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x20]);
    image.sections[0].size = 0x10;
    image.sections.push(Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x10,
        file_offset: Some(0x10),
        file_size: 0x10,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let scaled = Expr::bin(BinOp::Shl, Expr::reg(4, 64), Expr::number(2));
    let moved = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(2));
    let whole = Expr::reg(5, 64);
    let extended = Expr::SignExtend {
        value: Box::new(whole.clone()),
        width: 4,
    };
    for (held, width, index, kept) in [
        (&scaled, 64, &whole, 1),
        (&scaled, 32, &extended, 1),
        (&moved, 64, &whole, 2),
        (&moved, 32, &extended, 2),
    ] {
        let set = Stmt::assign(vlk_ir::ir::RegRef::new(5, width), held.clone());
        let address = Expr::bin(
            BinOp::Add,
            index.clone(),
            Expr::literal(0x2000, Origin::Unknown),
        );
        let mut ir = FunctionIr::single_block(Isa::Mips32, Vec::new());
        ir.code.blocks = vec![
            block(0, vec![set]),
            block(
                4,
                vec![
                    crate::testing::assign(VARIABLE_BASE, Expr::load(address, 4)),
                    ret(),
                ],
            ),
        ];
        drop_dead_constant_reads(&mut ir, &image);
        assert_eq!(ir.code.blocks[1].stmts.len(), kept, "{}", ir.render());
    }
}

#[test]
fn an_unused_read_goes_where_the_index_a_check_bounds_stays_in_the_table() {
    use super::drop_dead_constant_reads;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Cond, FunctionIr, RegRef, VARIABLE_BASE};
    use vlk_loader::loader::{Image, Section};
    let mut image = Image::from_code(Isa::RiscV32, 0x1000, vec![0; 0x20]);
    image.sections[0].size = 0x10;
    image.sections.push(Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x10,
        file_offset: Some(0x10),
        file_size: 0x10,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let set = |index: u16, value: Expr| Stmt::assign(RegRef { index, width: 64 }, value);
    let wrapped = |value: Expr| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    for (last, kept) in [(3, 3), (4, 4)] {
        let mut ir = FunctionIr::single_block(Isa::RiscV32, Vec::new());
        ir.code.blocks = vec![
            block(
                0,
                vec![Stmt::brif(
                    Cond::Hi,
                    Expr::reg(10, 32),
                    Expr::number(last),
                    8,
                )],
            ),
            block(
                4,
                vec![
                    set(
                        5,
                        wrapped(Expr::bin(BinOp::Shl, Expr::reg(10, 32), Expr::number(2))),
                    ),
                    set(
                        6,
                        wrapped(Expr::bin(
                            BinOp::Add,
                            Expr::reg(5, 64),
                            Expr::number(0x2000),
                        )),
                    ),
                    set(
                        VARIABLE_BASE,
                        Expr::Load {
                            addr: Box::new(Expr::reg(6, 64)),
                            width: 4,
                            signed: false,
                        },
                    ),
                    ret(),
                ],
            ),
            block(8, vec![ret()]),
        ];
        drop_dead_constant_reads(&mut ir, &image);
        assert_eq!(
            ir.code.blocks[1].stmts.len(),
            kept,
            "{last}: {}",
            ir.render()
        );
    }
}

#[test]
fn a_constant_a_landing_pad_reads_stays() {
    use super::drop_dead_constant_reads;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{FunctionIr, RegRef, VARIABLE_BASE};
    let image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x1000, vec![0; 0x20]);
    let set = |value| {
        Stmt::assign(
            RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            value,
        )
    };
    let read = || Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
    let slot = Expr::bin(
        vlk_ir::ir::BinOp::Add,
        Expr::reg(4, 64),
        Expr::number(-8i64 as u64),
    );
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            set(Expr::Load {
                addr: Box::new(slot),
                width: 8,
                signed: false,
            }),
            call(),
            set(Expr::number(0)),
            read(),
        ],
    );
    ir.code.blocks.push(block(0x40, vec![read()]));
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];

    drop_dead_constant_reads(&mut ir, &image);

    assert_eq!(ir.code.blocks[0].stmts.len(), 4, "{}", ir.render());
}

#[test]
fn an_unused_read_of_a_volatile_variable_stays() {
    use super::drop_dead_constant_reads;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, FunctionIr, VARIABLE_BASE};
    use vlk_types::types::{CType, DebugLocal};
    let image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x1000, vec![0; 0x20]);
    for (ty, kept) in [("volatile int", 2), ("int", 1)] {
        let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(-8i64 as u64));
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                crate::testing::assign(VARIABLE_BASE, Expr::load(slot, 4)),
                ret(),
            ],
        );
        ir.frame.debug_locals = vec![DebugLocal {
            name: "polled".to_owned(),
            ty: CType::Named(ty.into()),
            slot: -8,
            size: 4,
        }];
        drop_dead_constant_reads(&mut ir, &image);
        assert_eq!(ir.code.blocks[0].stmts.len(), kept, "{ty}");
    }
}

#[test]
fn a_constant_subtracted_from_an_index_moves_the_base_of_a_table() {
    use vlk_ir::ir::BinOp;
    // table[i - 1]: 0x2000 + (i << 2) - 4
    let index = Expr::bin(BinOp::Shl, Expr::reg(4, 64), Expr::number(2));
    let sum = Expr::unfolded(BinOp::Add, Expr::address(0x2000), index);
    let addr = Expr::unfolded(BinOp::Sub, sum, Expr::number(4));
    assert_eq!(super::based_at(&addr, &|_| None), Some(0x1ffc));
}
