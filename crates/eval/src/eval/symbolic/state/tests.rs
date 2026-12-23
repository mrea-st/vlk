use super::*;
use crate::emulation::{Executable, Loaded};

#[test]
fn known_widths_preserve_unsigned_bounds() {
    if !smt::Proofs::available() {
        return;
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/alt.o");
    let binary = Loaded::open(&path);
    let address = *binary
        .image()
        .functions
        .keys()
        .next()
        .expect("fixture function");
    let state = State::new(
        &binary,
        &vlk_base::addr::format(address),
        &Options::default(),
    )
    .expect("bounds state");
    let value = state.symbolic().expect("symbolic integer");
    for bits in [0, 1, 8, 16, 32, 64] {
        let narrowed = state.low(&value, bits).expect("narrow value");
        let maximum = semantics::mask(bits);
        assert_eq!(
            state.bounds(&narrowed).expect("unsigned bounds"),
            Some((0, maximum))
        );
        let mut fork = state.clone();
        fork.constrain(Cond::Eq, &narrowed, &Term::constant(maximum), 64)
            .expect("maximum constraint");
        assert_eq!(
            fork.evaluate(&narrowed, 2).expect("maximum value"),
            [maximum]
        );
    }
    let predicate = state
        .predicate(&format!("(= {} {})", value.text, smt::constant(42)))
        .expect("predicate");
    assert_eq!(
        state.evaluate(&predicate, 3).expect("boolean values"),
        [0, 1]
    );
}

#[test]
fn an_invalid_switch_target_does_not_discard_other_cases() {
    if !smt::Proofs::available() {
        return;
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/alt.o");
    let binary = Loaded::open(&path);
    let address = *binary
        .image()
        .functions
        .keys()
        .next()
        .expect("fixture function");
    let options = Options {
        arguments: vec![0],
        ..Options::default()
    };
    let mut state =
        State::new(&binary, &vlk_base::addr::format(address), &options).expect("switch state");
    let register = state.convention.arguments()[0];
    state.cursor = Cursor::new(Rc::new(Code::new(vec![
        Block {
            start: 0,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index: Expr::reg(register, 64),
                    cases: vec![(0, u64::MAX), (1, 1)],
                    default: Some(2),
                    open: false,
                },
            }],
        },
        Block {
            start: 1,
            stmts: vec![Stmt::ret(Expr::number(1))],
        },
        Block {
            start: 2,
            stmts: vec![Stmt::ret(Expr::number(0))],
        },
    ])));
    let Step::Branch(states) = state.step(&binary, &[]).expect("switch successors") else {
        panic!("symbolic switch must fork");
    };
    assert_eq!(states.len(), 3);
    let mut returned = Vec::new();
    let mut invalid = 0;
    for mut state in states {
        match state.step(&binary, &[]).expect("case step") {
            Step::Stopped(Stop::Return) => {
                let term = state
                    .read_register(vlk_arch::arch::RETURN)
                    .expect("case return");
                returned.extend(state.evaluate(&term, 1).expect("case value"));
            }
            Step::Stopped(Stop::Failed(reason)) if reason.contains("unmapped code at") => {
                invalid += 1
            }
            _ => panic!("unexpected switch case outcome"),
        }
    }
    returned.sort_unstable();
    assert_eq!(returned, [0, 1]);
    assert_eq!(invalid, 1);
}

#[test]
fn barriers_have_no_effect_in_one_thread() {
    use vlk_ir::ir::{MachineInstruction, Ordering};
    if !smt::Proofs::available() {
        return;
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/alt.o");
    let binary = Loaded::open(&path);
    let address = *binary
        .image()
        .functions
        .keys()
        .next()
        .expect("fixture function");
    let mut state = State::new(
        &binary,
        &vlk_base::addr::format(address),
        &Options::default(),
    )
    .expect("barrier state");
    let barrier = |instruction| Stmt::machine(instruction, Vec::new(), Vec::new());
    state.cursor = Cursor::new(Rc::new(Code::new(vec![Block {
        start: 0,
        stmts: vec![
            barrier(MachineInstruction::Fence(Ordering::SeqCst)),
            barrier(MachineInstruction::X86Fence { stores: true }),
            Stmt::ret(Expr::number(7)),
        ],
    }])));
    assert!(matches!(
        state.step(&binary, &[]).expect("barrier step"),
        Step::Stopped(Stop::Return)
    ));
    let term = state
        .read_register(vlk_arch::arch::RETURN)
        .expect("returned value");
    assert_eq!(state.evaluate(&term, 1).expect("one value"), [7]);
}

#[test]
fn a_masked_load_gives_zero_for_the_lanes_its_mask_leaves_out() {
    use vlk_ir::ir::MachineInstruction::{LoadLanes, StoreLanes};
    if !smt::Proofs::available() {
        return;
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/alt.o");
    let binary = Loaded::open(&path);
    let address = *binary
        .image()
        .functions
        .keys()
        .next()
        .expect("fixture function");
    let mut state = State::new(
        &binary,
        &vlk_base::addr::format(address),
        &Options::default(),
    )
    .expect("a state");
    let sp = Expr::reg(vlk_arch::arch::stack_pointer(binary.image().isa), 64);
    let slot = Expr::bin(vlk_ir::ir::BinOp::Sub, sp, Expr::number(64));
    let shape = (2, 32);
    state.cursor = Cursor::new(Rc::new(Code::new(vec![Block {
        start: 0,
        stmts: vec![
            Stmt::store(slot.clone(), Expr::number(0x1111_1111_2222_2222), 8),
            Stmt::machine(
                StoreLanes {
                    lanes: shape.0,
                    bits: shape.1,
                },
                vec![
                    slot.clone(),
                    Expr::number(0b10),
                    Expr::number(0x3333_3333_4444_4444),
                ],
                Vec::new(),
            ),
            Stmt::machine(
                LoadLanes {
                    lanes: shape.0,
                    bits: shape.1,
                },
                vec![slot, Expr::number(0b10)],
                vec![vlk_ir::ir::RegRef {
                    index: vlk_arch::arch::RETURN,
                    width: 64,
                }],
            ),
            Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 64)),
        ],
    }])));
    assert!(matches!(
        state.step(&binary, &[]).expect("a step"),
        Step::Stopped(Stop::Return)
    ));
    let term = state
        .read_register(vlk_arch::arch::RETURN)
        .expect("returned value");
    assert_eq!(
        state.evaluate(&term, 1).expect("one value"),
        [0x3333_3333_0000_0000]
    );
}

#[test]
fn smt_defined_bits_survive_partial_writes() {
    use vlk_ir::ir::BinOp;
    use vlk_smt::smt::Proofs;
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for op in [BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Shl, BinOp::Shr] {
        for mask in [0, 0xff, 0xffff, 0xffff_0000, u64::MAX] {
            for constant in [
                None,
                Some(0),
                Some(1),
                Some(8),
                Some(0xff),
                Some(!0xff),
                Some(64),
            ] {
                let mut a = Term::constant(0);
                a.concrete = None;
                a.defined = mask;
                let mut b = Term::constant(constant.unwrap_or(0));
                if constant.is_none() {
                    b.concrete = None;
                    b.defined = mask;
                }
                let defined = smt::constant(defined_binary(op, &a, &b));
                let operation = match op {
                    BinOp::And => "bvand",
                    BinOp::Or => "bvor",
                    BinOp::Xor => "bvxor",
                    BinOp::Shl => "bvshl",
                    BinOp::Shr => "bvlshr",
                    _ => unreachable!(),
                };
                let left = constant.map_or_else(|| "r1".into(), smt::constant);
                let right = constant.map_or_else(|| "r3".into(), smt::constant);
                let left = if matches!(op, BinOp::Shl | BinOp::Shr) {
                    format!("(bvand {left} {})", smt::constant(63))
                } else {
                    left
                };
                let right = if matches!(op, BinOp::Shl | BinOp::Shr) {
                    format!("(bvand {right} {})", smt::constant(63))
                } else {
                    right
                };
                let assumption = format!(
                    "(and (= (bvand r0 {0}) (bvand r2 {0})) (= (bvand r1 {0}) (bvand r3 {0})))",
                    smt::constant(mask)
                );
                proofs.predicate(format!("{op:?} {mask:x} {constant:?}"), &format!("(=> {assumption} (= (bvand ({operation} r0 {left}) {defined}) (bvand ({operation} r2 {right}) {defined})))"), "true");
            }
        }
    }
    proofs.counterexample(
        "undefined high byte",
        "(bvand r0 #xffffffffffffffff)",
        "(bvand r0 #x00000000000000ff)",
    );
    proofs.check();
}

#[cfg(unix)]
#[test]
fn a_search_stopped_inside_an_instruction_reports_the_time_and_not_a_result() {
    if !smt::Proofs::available() {
        return;
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/alt.o");
    let binary = Loaded::open(&path);
    let address = *binary
        .image()
        .functions
        .keys()
        .next()
        .expect("fixture function");
    let options = Options {
        arguments: vec![0],
        find: vec![vlk_base::addr::Word::Integer(1)],
        ..Options::default()
    };
    let mut state =
        State::new(&binary, &vlk_base::addr::format(address), &options).expect("a state");
    let register = state.convention.arguments()[0];
    state.cursor = Cursor::new(Rc::new(Code::new(vec![Block {
        start: 0,
        stmts: vec![Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(register, 64),
                cases: vec![(0, 0)],
                default: Some(0),
                open: false,
            },
        }],
    }])));
    // It answers when it starts and for the state, and not for the cases of the switch.
    let solver = Solver::command("sh -c 'echo sat; echo sat; while read -r line; do :; done'");
    *state.solver.borrow_mut() = solver.expect("a solver");
    state.limit(Some(Instant::now() + std::time::Duration::from_millis(200)));
    let result = state.explore(&binary, &options);
    assert!(matches!(result, Err(Error::TimedOut)), "{result:?}");
}
