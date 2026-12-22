use super::*;
use vlk_types::types::{CallKind, Convention as CallingConvention};

const ISA: vlk_base::target::Isa = vlk_base::target::Isa::X86_64;

fn setup(memory: &[(u64, u64)]) -> Setup<'_> {
    Setup {
        seed: 5,
        convention: Convention {
            arguments: &[7, 6],
            clobbered: &[0],
        },
        registers: &[(7, 0x1000)],
        memory,
        step_limit: 100,
    }
}

fn data() -> Data {
    Data::new(vec![
        DataRange {
            start: 0x1000,
            bytes: b"constant\0".to_vec(),
            read_only: true,
        },
        DataRange {
            start: 0x2000,
            bytes: vec![0x11, 0x22, 0x33, 0x44],
            read_only: false,
        },
    ])
}

fn load(addr: u64, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::Const(addr)),
        width,
        signed: false,
    }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { at: None, value }
}

fn store(addr: u64, value: u64, width: u8) -> Stmt {
    Stmt::Store {
        at: None,
        addr: Expr::Const(addr),
        value: Expr::Const(value),
        width,
    }
}

fn returned(outcome: &Outcome) -> u64 {
    match outcome {
        Outcome::Return { value, .. } => *value,
        other => panic!("{other:?}"),
    }
}

/// Memory nothing wrote reads the data's bytes, and memory outside it the
/// hash, as without data.
#[test]
fn unwritten_memory_reads_the_data_then_the_hash() {
    let data = data();
    let ir = FunctionIr::single_block(ISA, vec![ret(load(0x1000, 8))]);
    let outcome = run_with_data(&ir, &setup(&[]), &data, &mut Unobserved);
    assert_eq!(returned(&outcome), u64::from_le_bytes(*b"constant"));

    // The last byte of a range, then three past its end.
    let ir = FunctionIr::single_block(ISA, vec![ret(load(0x2003, 4))]);
    let outcome = run_with_data(&ir, &setup(&[]), &data, &mut Unobserved);
    let hashed = (1..4).fold(0x44, |value, offset| {
        value | (hash(5, 0x2003 + offset) & 0xff) << (8 * offset)
    });
    assert_eq!(returned(&outcome), hashed);
    assert_eq!(returned(&run(&ir, &setup(&[]))) & !0xff, hashed & !0xff);
}

/// What the run or its setup writes reads back over the data.
#[test]
fn written_memory_reads_over_the_data() {
    let data = data();
    let ir = FunctionIr::single_block(ISA, vec![store(0x2000, 0xaa, 1), ret(load(0x2000, 2))]);
    let outcome = run_with_data(&ir, &setup(&[]), &data, &mut Unobserved);
    assert_eq!(returned(&outcome), 0x22aa);
    let Outcome::Return { memory, .. } = outcome else {
        unreachable!("returned above")
    };
    assert_eq!(memory, [(0x2000, 0xaa)].into());

    let ir = FunctionIr::single_block(ISA, vec![ret(load(0x2000, 1))]);
    let memory = [(0x2000, 0x77)];
    let outcome = run_with_data(&ir, &setup(&memory), &data, &mut Unobserved);
    assert_eq!(returned(&outcome), 0x77);
}

/// A store that reaches read-only data traps before it writes, even with
/// one byte of it.
#[test]
fn a_store_to_read_only_data_traps() {
    let data = data();
    for addr in [0x1000, 0x0ffd] {
        let ir = FunctionIr::single_block(
            ISA,
            vec![store(0x3000, 1, 1), store(addr, 0, 4), ret(Expr::Const(0))],
        );
        let outcome = run_with_data(&ir, &setup(&[]), &data, &mut Unobserved);
        assert_eq!(
            outcome,
            Outcome::Trap {
                calls: Vec::new(),
                memory: [(0x3000, 1)].into(),
            }
        );
    }
}

/// The observer sees each call with the registers and memory it is made
/// with, and the outcome lists the same calls.
#[test]
fn the_observer_sees_each_call_as_it_is_made() {
    let data = data();
    let call = Stmt::Call {
        kind: CallKind::Invoke,
        target: Some(0x4000),
        through: None,
        convention: CallingConvention::Lp64,
        args: None,
        floats_named: false,
        outputs: vec![vlk_ir::ir::CallOutput {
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
        at: Some(0x10),
    };
    let ir = FunctionIr::single_block(
        ISA,
        vec![
            store(0x1_0000, 0x61, 1),
            call,
            Stmt::Br {
                at: Some(0x14),
                target: Some(0x5000),
            },
        ],
    );
    let mut seen = Vec::new();
    let outcome = run_with_data(
        &ir,
        &setup(&[]),
        &data,
        &mut |call: &Call, at: Option<u64>, state: &dyn CallState| {
            let text: Vec<u8> = (0..9).map(|offset| state.byte(0x1000 + offset)).collect();
            seen.push((
                call.target,
                at,
                state.register(7),
                text,
                state.written(0x1_0000),
                state.written(0x1000),
            ));
        },
    );
    assert_eq!(
        seen,
        [
            (
                Some(0x4000),
                Some(0x10),
                0x1000,
                b"constant\0".to_vec(),
                true,
                false
            ),
            // The call changed the argument register, to zero as it is
            // no result.
            (
                Some(0x5000),
                Some(0x14),
                0,
                b"constant\0".to_vec(),
                true,
                false
            ),
        ]
    );
    let Outcome::Return { calls, .. } = outcome else {
        panic!("{outcome:?}")
    };
    let targets: Vec<_> = calls.iter().map(|call| call.target).collect();
    assert_eq!(targets, [Some(0x4000), Some(0x5000)]);
}

/// The observer sees the start of each block the run enters, as often as
/// it enters it.
#[test]
fn the_observer_sees_each_block_entered() {
    struct Blocks(Vec<u64>);
    impl Observer for Blocks {
        fn block(&mut self, start: u64) {
            self.0.push(start);
        }
    }
    let mut ir = FunctionIr::single_block(
        ISA,
        vec![Stmt::Br {
            at: None,
            target: Some(0x20),
        }],
    );
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x10,
        stmts: vec![Stmt::Trap { at: None }],
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x20,
        stmts: vec![Stmt::Ret {
            value: Expr::Const(1),
            at: None,
        }],
    });
    let mut blocks = Blocks(Vec::new());
    run_with_data(&ir, &setup(&[]), &data(), &mut blocks);
    assert_eq!(blocks.0, [0, 0x20]);
}

/// A run over data names the page of each byte it reads or writes, both
/// pages of an access that crosses from one into the next.
#[test]
fn the_observer_sees_the_pages_touched() {
    struct Pages(std::collections::BTreeSet<u64>);
    impl Observer for Pages {
        fn touched(&mut self, pages: std::collections::BTreeSet<u64>) {
            self.0 = pages;
        }
    }
    let ir = FunctionIr::single_block(
        ISA,
        vec![
            Stmt::Store {
                addr: Expr::Const(0x7ffe),
                value: Expr::Const(0),
                width: 4,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Load {
                    addr: Box::new(Expr::Const(0x3_0010)),
                    width: 1,
                    signed: false,
                },
                at: None,
            },
        ],
    );
    let mut pages = Pages(Default::default());
    run_with_data(&ir, &setup(&[]), &data(), &mut pages);
    assert_eq!(pages.0, [7, 8, 0x30].into());
}
