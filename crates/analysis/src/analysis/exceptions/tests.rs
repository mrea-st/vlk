use super::{receive_exceptions, split_at_unwinding_calls};
use vlk_base::target::Isa;
use vlk_ir::ir::{
    BinOp, Block, Call, CallOutput, EXCEPTION, Expr, FunctionIr, Operation, RegRef, SELECTOR, Stmt,
    StmtKind,
};
use vlk_types::types::{CallKind, Convention, Registers};

const PAD: u64 = 0x100;
/// rbx and r12, which a call keeps.
const KEPT: [u16; 2] = [3, 12];

fn call(at: u64) -> Stmt {
    Stmt {
        at: Some(at),
        kind: StmtKind::Call(Call {
            target: Some(0x9000),
            args: Some(Vec::new()),
            clobbers: Some(Registers::from_iter([0])),
            outputs: vec![CallOutput {
                register: 0,
                dest: RegRef {
                    index: 0,
                    width: 64,
                },
            }],
            ..Call::new(CallKind::Invoke, Convention::SysV)
        }),
    }
}

fn add(register: u16, at: Option<u64>) -> Stmt {
    Stmt {
        at,
        kind: StmtKind::Assign {
            dest: RegRef {
                index: register,
                width: 64,
            },
            value: Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::number(1)),
        },
    }
}

fn returns(register: u16, at: u64) -> Stmt {
    Stmt {
        at: Some(at),
        kind: StmtKind::Ret {
            instruction: None,
            value: Expr::reg(register, 64),
        },
    }
}

/// The starts and lengths of the blocks of a function whose landing pad
/// reads the first kept register and protects 0x10 to 0x20.
fn split(stmts: Vec<Stmt>) -> Vec<(u64, usize)> {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.code.blocks[0].start = 0x10;
    ir.code.blocks.push(Block {
        start: PAD,
        stmts: vec![returns(KEPT[0], PAD)],
    });
    ir.code.landing_pads = vec![(PAD, vec![(0x10, 0x20)])];
    split_at_unwinding_calls(&mut ir);
    ir.code
        .blocks
        .iter()
        .map(|block| (block.start, block.stmts.len()))
        .collect()
}

#[test]
fn a_block_ends_at_a_call_that_unwinds_before_a_write_its_pad_reads() {
    let blocks = split(vec![
        call(0x10),
        add(KEPT[0], Some(0x14)),
        call(0x18),
        add(KEPT[0], Some(0x1c)),
        returns(0, 0x20),
    ]);
    assert_eq!(blocks, [(0x10, 1), (0x14, 2), (0x1c, 2), (PAD, 1)]);
}

#[test]
fn a_block_stays_whole_where_its_pad_reads_what_it_leaves() {
    // The pad reads neither register written, the write comes first, or
    // the call lies past what the pad protects.
    let whole = |stmts: Vec<Stmt>| {
        let count = stmts.len();
        assert_eq!(split(stmts), [(0x10, count), (PAD, 1)]);
    };
    whole(vec![
        call(0x10),
        add(KEPT[1], Some(0x14)),
        add(0, Some(0x18)),
        returns(0, 0x1c),
    ]);
    whole(vec![add(KEPT[0], Some(0x10)), call(0x14), returns(0, 0x18)]);
    whole(vec![call(0x20), add(KEPT[0], Some(0x24)), returns(0, 0x28)]);
}

#[test]
fn statements_without_an_address_stay_with_the_instruction_after_them() {
    let blocks = split(vec![
        call(0x10),
        add(0, Some(0x10)),
        add(KEPT[1], None),
        add(KEPT[0], Some(0x14)),
        returns(0, 0x18),
    ]);
    assert_eq!(blocks, [(0x10, 2), (0x14, 3), (PAD, 1)]);
}

#[test]
fn blocks_after_a_landing_pad_read_what_the_unwinder_left() {
    // The pad reads rax and rdx only past its first block, and rcx, which no unwinder
    // restores; rbx is restored, and rsi is read by nothing.
    let set = |index: u16, value: Expr| Stmt {
        at: None,
        kind: StmtKind::Assign {
            dest: RegRef { index, width: 64 },
            value,
        },
    };
    let store = |register: u16| Stmt {
        at: Some(PAD + 8),
        kind: StmtKind::Store {
            addr: Expr::reg(KEPT[0], 64),
            value: Expr::reg(register, 64),
            width: 8,
        },
    };
    let pad = |first: Vec<Stmt>| {
        let block = |start, stmts| Block { start, stmts };
        let mut blocks = vec![
            block(
                0x10,
                vec![set(0, Expr::number(8)), call(0x10), Stmt::trap()],
            ),
            block(PAD, first),
            block(
                PAD + 8,
                vec![store(0), store(2), store(1), returns(0, PAD + 9)],
            ),
        ];
        receive_exceptions(&mut blocks, &[(PAD, vec![(0x10, 0x20)])], Convention::SysV);
        blocks.swap_remove(1).stmts
    };
    let exception = set(0, Expr::reg(EXCEPTION, 64));
    let unknown = set(1, Expr::apply(Operation::Undefined, Vec::new()));
    let selector = set(2, Expr::reg(SELECTOR, 64));
    assert_eq!(
        pad(Vec::new()),
        [exception.clone(), unknown.clone(), selector]
    );
    // What the pad writes itself it does not receive.
    let own = set(2, Expr::number(1));
    assert_eq!(pad(vec![own.clone()]), [exception, unknown, own]);
}
