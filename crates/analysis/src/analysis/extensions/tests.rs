use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, CallOutput, Cond, RegRef};
use vlk_types::types::{CallKind, Convention};

const WORD: Extension = Extension {
    bits: 32,
    width: 64,
    signed: true,
};

/// a1 under n64: v0, v1 and a0 come first.
const A1: u16 = 3;

fn r(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn word(index: u16) -> Expr {
    Expr::SignExtend {
        value: Box::new(Expr::reg(index, 32)),
        width: 4,
    }
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Bin {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn call(target: u64, through: Option<Expr>) -> Stmt {
    Stmt::Call {
        kind: CallKind::Invoke,
        target: Some(target),
        through,
        convention: Convention::N64,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vec![CallOutput {
            register: 0,
            dest: RegRef {
                index: 0,
                width: 64,
            },
        }],
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

/// A use of all 64 bits of `index`.
fn kept(index: u16) -> Stmt {
    Stmt::Store {
        at: None,
        addr: r(29),
        value: r(index),
        width: 8,
    }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { at: None, value }
}

fn mips64(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::Mips64, stmts);
    ir.convention = Convention::N64;
    ir
}

fn assumed(ir: &mut FunctionIr) -> Vec<Stmt> {
    assume(ir);
    ir.blocks
        .iter()
        .flat_map(|block| block.stmts.clone())
        .collect()
}

#[test]
fn a_declared_narrow_argument_reads_as_its_extended_low_bits_where_they_matter() {
    let mut ir = mips64(vec![
        assign(16, bin(BinOp::Shl, r(A1), Expr::Const(4))),
        // The low word alone decides a word operation, a narrow
        // destination, a mask and a long shift.
        assign(
            17,
            Expr::SignExtend {
                value: Box::new(bin(BinOp::Sub, r(A1), r(A1 + 1))),
                width: 4,
            },
        ),
        Stmt::Assign {
            dest: RegRef {
                index: 18,
                width: 32,
            },
            value: bin(BinOp::Add, r(A1), Expr::Const(1)),
            at: None,
        },
        assign(19, bin(BinOp::And, r(A1), Expr::Const(0xff))),
        assign(20, bin(BinOp::Shl, r(A1), Expr::Const(40))),
        kept(16),
        kept(17),
        kept(18),
        kept(19),
        kept(20),
        ret(r(A1)),
    ]);
    ir.entry_extensions = [(A1, WORD)].into();
    assert_eq!(
        assumed(&mut ir),
        vec![
            assign(16, bin(BinOp::Shl, word(A1), Expr::Const(4))),
            assign(
                17,
                Expr::SignExtend {
                    value: Box::new(bin(BinOp::Sub, r(A1), r(A1 + 1))),
                    width: 4,
                },
            ),
            Stmt::Assign {
                dest: RegRef {
                    index: 18,
                    width: 32,
                },
                value: bin(BinOp::Add, r(A1), Expr::Const(1)),
                at: None,
            },
            assign(19, bin(BinOp::And, r(A1), Expr::Const(0xff))),
            assign(20, bin(BinOp::Shl, r(A1), Expr::Const(40))),
            kept(16),
            kept(17),
            kept(18),
            kept(19),
            kept(20),
            ret(word(A1)),
        ]
    );
}

#[test]
fn a_comparison_reads_the_whole_extended_value() {
    let mut ir = mips64(vec![
        Stmt::Brif {
            at: None,
            cond: Cond::Ge,
            lhs: Expr::Const(0),
            rhs: r(A1),
            target: 0,
        },
        ret(Expr::Const(0)),
    ]);
    ir.entry_extensions = [(A1, WORD)].into();
    assert_eq!(
        assumed(&mut ir)[0],
        Stmt::Brif {
            at: None,
            cond: Cond::Ge,
            lhs: Expr::Const(0),
            rhs: word(A1),
            target: 0,
        }
    );
}

#[test]
fn only_the_value_the_function_enters_with_is_extended() {
    let mut ir = mips64(vec![
        assign(16, r(A1)),
        assign(
            A1,
            Expr::Load {
                addr: Box::new(r(A1 + 1)),
                width: 8,
                signed: false,
            },
        ),
        kept(16),
        ret(r(A1)),
    ]);
    ir.entry_extensions = [(A1, WORD)].into();
    let stmts = assumed(&mut ir);
    assert_eq!(stmts[0], assign(16, word(A1)));
    assert_eq!(stmts[3], ret(r(A1)));
}

#[test]
fn a_narrow_read_keeps_its_width() {
    let byte = Extension {
        bits: 8,
        width: 64,
        signed: true,
    };
    let mut ir = mips64(vec![Stmt::Brif {
        at: None,
        cond: Cond::Cc,
        lhs: Expr::reg(A1, 32),
        rhs: Expr::Const(0xffff_fff0),
        target: 0,
    }]);
    ir.entry_extensions = [(A1, byte)].into();
    let extended = bin(
        BinOp::And,
        Expr::SignExtend {
            value: Box::new(Expr::reg(A1, 8)),
            width: 1,
        },
        Expr::Const(0xffff_ffff),
    );
    assert_eq!(vlk_ir::ir::semantics::width(&extended), 32);
    assert_eq!(
        assumed(&mut ir)[0],
        Stmt::Brif {
            at: None,
            cond: Cond::Cc,
            lhs: extended,
            rhs: Expr::Const(0xffff_fff0),
            target: 0,
        }
    );
}

#[test]
fn a_zero_extension_is_not_written_into_reads() {
    let stmts = vec![ret(r(A1))];
    let mut ir = mips64(stmts.clone());
    ir.entry_extensions = [(
        A1,
        Extension {
            bits: 16,
            width: 64,
            signed: false,
        },
    )]
    .into();
    assert_eq!(assumed(&mut ir), stmts);
}

#[test]
fn a_call_to_a_function_declared_to_return_a_narrow_integer_leaves_it_extended() {
    let mut ir = mips64(vec![
        call(0x2000, None),
        assign(16, r(0)),
        call(0x3000, None),
        assign(17, r(0)),
        call(0x2000, Some(r(25))),
        kept(16),
        kept(17),
        ret(r(0)),
    ]);
    ir.result_extensions.callees = [(0x2000, WORD)].into();
    // Only the result of the direct call to the declared callee: another
    // callee, or a call through a pointer, may return anything.
    assert_eq!(
        assumed(&mut ir),
        vec![
            call(0x2000, None),
            assign(16, word(0)),
            call(0x3000, None),
            assign(17, r(0)),
            call(0x2000, Some(r(25))),
            kept(16),
            kept(17),
            ret(r(0)),
        ]
    );
}

#[test]
fn nothing_is_assumed_without_a_declaration() {
    let stmts = vec![call(0x2000, None), ret(r(A1))];
    let mut ir = mips64(stmts.clone());
    assert_eq!(assumed(&mut ir), stmts);
    ir.blocks = vec![Block {
        start: 0,
        stmts: stmts.clone(),
    }];
    ir.entry_extensions = [(A1 + 1, WORD)].into();
    assert_eq!(assumed(&mut ir), stmts);
}

#[test]
fn a_copy_only_its_low_bits_are_used_of_is_left_alone() {
    let stmts = vec![
        assign(16, r(A1)),
        Stmt::Store {
            at: None,
            addr: r(29),
            value: r(16),
            width: 4,
        },
        assign(17, bin(BinOp::Add, r(A1), Expr::Const(1))),
        assign(18, r(17)),
        Stmt::Store {
            at: None,
            addr: r(29),
            value: r(18),
            width: 8,
        },
        ret(Expr::Const(0)),
    ];
    let mut ir = mips64(stmts.clone());
    ir.entry_extensions = [(A1, WORD)].into();
    let mut expected = stmts;
    expected[2] = assign(17, bin(BinOp::Add, word(A1), Expr::Const(1)));
    assert_eq!(assumed(&mut ir), expected);
}

#[test]
fn forgetting_reads_each_extension_of_an_extended_value_as_the_value() {
    let compared = |lhs: Expr| Stmt::Brif {
        at: None,
        cond: Cond::Lt,
        lhs,
        rhs: r(A1 + 1),
        target: 0,
    };
    let narrow = bin(BinOp::And, word(A1), Expr::Const(0xffff_ffff));
    let mut ir = mips64(vec![
        compared(word(A1)),
        assign(16, narrow),
        // An extension from other than the bits the ABI extends, and one of
        // a value it does not, stay.
        assign(
            17,
            Expr::SignExtend {
                value: Box::new(Expr::reg(A1, 16)),
                width: 2,
            },
        ),
        assign(18, word(A1 + 1)),
        kept(16),
        kept(17),
        kept(18),
        ret(Expr::Const(0)),
    ]);
    ir.entry_extensions = [(A1, WORD)].into();
    let stmts = {
        forget(&mut ir);
        ir.blocks[0].stmts.clone()
    };
    assert_eq!(stmts[0], compared(r(A1)));
    assert_eq!(stmts[1], assign(16, Expr::reg(A1, 32)),);
    assert_eq!(
        stmts[2],
        assign(
            17,
            Expr::SignExtend {
                value: Box::new(Expr::reg(A1, 16)),
                width: 2,
            },
        )
    );
    assert_eq!(stmts[3], assign(18, word(A1 + 1)));
}

/// A call through a pointer whose declaration says what it returns leaves
/// the result extended as a direct call does; it is known by its address.
#[test]
fn a_call_through_a_declared_pointer_leaves_its_result_extended() {
    let through = |at: u64| Stmt::Call {
        kind: CallKind::Invoke,
        target: None,
        through: Some(r(25)),
        convention: Convention::N64,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vec![CallOutput {
            register: 0,
            dest: RegRef {
                index: 0,
                width: 64,
            },
        }],
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(at),
    };
    let mut ir = mips64(vec![
        through(0x40),
        assign(16, r(0)),
        through(0x50),
        assign(17, r(0)),
        kept(16),
        kept(17),
        ret(Expr::Const(0)),
    ]);
    ir.result_extensions.sites = [(0x40, WORD)].into();
    let stmts = assumed(&mut ir);
    assert_eq!(stmts[1], assign(16, word(0)));
    assert_eq!(stmts[3], assign(17, r(0)));
}

/// A 32-bit ABI extends a halfword to the word its register holds: a read
/// of the word reads the extension, under the word's mask, and forgetting
/// reads it back as the register.
#[test]
fn a_word_register_reads_its_extended_halfword() {
    let half = Extension {
        bits: 16,
        width: 32,
        signed: true,
    };
    let compared = |lhs: Expr| Stmt::Brif {
        at: None,
        cond: Cond::Lt,
        lhs,
        rhs: Expr::Const(0),
        target: 0,
    };
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![compared(Expr::reg(1, 32)), ret(Expr::Const(0))],
    );
    ir.convention = Convention::Aapcs32;
    ir.entry_extensions = [(1, half)].into();
    let extended = bin(
        BinOp::And,
        Expr::SignExtend {
            value: Box::new(Expr::reg(1, 16)),
            width: 2,
        },
        Expr::Const(0xffff_ffff),
    );
    assert_eq!(assumed(&mut ir)[0], compared(extended));
    forget(&mut ir);
    assert_eq!(ir.blocks[0].stmts[0], compared(Expr::reg(1, 32)));
}

/// Apple's `AArch64` ABI extends a halfword argument to 32 bits alone: a
/// read of its word reads the extension, one of the whole register does
/// not, and forgetting leaves an extension read as 64 bits alone.
#[test]
fn an_extension_to_a_word_says_nothing_of_the_bits_above() {
    let half = Extension {
        bits: 16,
        width: 32,
        signed: true,
    };
    let compared = |lhs: Expr| Stmt::Brif {
        at: None,
        cond: Cond::Lt,
        lhs,
        rhs: Expr::Const(0),
        target: 0,
    };
    let sixteen = || Expr::SignExtend {
        value: Box::new(Expr::reg(1, 16)),
        width: 2,
    };
    let stmts = vec![
        compared(Expr::reg(1, 32)),
        compared(Expr::reg(1, 64)),
        compared(sixteen()),
        ret(Expr::Const(0)),
    ];
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.convention = Convention::Aapcs64;
    ir.entry_extensions = [(1, half)].into();
    let stmts = assumed(&mut ir);
    assert_eq!(
        stmts[0],
        compared(bin(BinOp::And, sixteen(), Expr::Const(0xffff_ffff)))
    );
    assert_eq!(stmts[1], compared(Expr::reg(1, 64)));
    forget(&mut ir);
    assert_eq!(ir.blocks[0].stmts[0], compared(Expr::reg(1, 32)));
    assert_eq!(ir.blocks[0].stmts[2], compared(sixteen()));
}

/// A word read of a stack argument its declaration makes a short.
#[test]
fn a_read_of_a_narrow_stack_arguments_word_reads_its_value_and_extends_it() {
    const SP: u16 = 29;
    let blocks = [Block {
        start: 0,
        stmts: Vec::new(),
    }];
    let frames = vlk_ir::ir::memory::frame_addresses(&blocks, SP, true).unwrap();
    let load = |offset: u64, width, signed| Expr::Load {
        addr: Box::new(bin(BinOp::Add, r(SP), Expr::Const(offset))),
        width,
        signed,
    };
    let read = |mut expr: Expr, signed, big_endian| {
        let slot = Slot {
            offset: 16,
            size: 4,
            extension: Extension {
                bits: 16,
                width: 32,
                signed,
            },
        };
        narrow_reads(&mut expr, &frames[0], &[slot], big_endian);
        expr
    };
    let masked = |value| bin(BinOp::And, value, Expr::Const(0xffff_ffff));
    assert_eq!(read(load(16, 4, true), true, false), load(16, 2, true));
    assert_eq!(
        read(load(16, 4, false), true, false),
        masked(load(16, 2, true))
    );
    assert_eq!(read(load(16, 4, false), false, false), load(16, 2, false));
    let last = Expr::Load {
        addr: Box::new(bin(
            BinOp::Add,
            bin(BinOp::Add, r(SP), Expr::Const(16)),
            Expr::Const(2),
        )),
        width: 2,
        signed: false,
    };
    assert_eq!(read(load(16, 4, false), false, true), last);
    // The value itself, a byte of it, and the next argument.
    for expr in [load(16, 2, true), load(16, 1, false), load(20, 4, false)] {
        assert_eq!(read(expr.clone(), true, false), expr);
    }
}
