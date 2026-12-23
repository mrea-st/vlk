use super::*;
use vlk_analysis::passes::frame_objects::{ArgumentReach, FrameObjects};
use vlk_base::target::Isa;
use vlk_ir::ir::BinOp;
use vlk_types::types::Convention;

const SP: u16 = vlk_arch::arch::x86::RSP;

fn frame(offset: i64) -> Expr {
    Expr::unfolded(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset as u64))
}

fn store(offset: i64, width: u8) -> Stmt {
    Stmt::store(frame(offset), Expr::number(0), width)
}

fn call(args: Vec<Expr>) -> Stmt {
    Stmt {
        at: Some(0x1004),
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args: Some(args),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    }
}

/// The outcome for a function of `stmts` whose frame holds `objects`.
fn checked(stmts: Vec<Stmt>, objects: Vec<(i64, u64)>, reaches: Vec<ArgumentReach>) -> Outcome {
    let ir = FunctionIr::single_block(Isa::X86_64, stmts);
    check(&ir, &FrameObjects { objects, reaches })
}

#[test]
fn accesses_inside_their_objects_hold_and_none_to_other_bytes_does() {
    let checked = |stmts| checked(stmts, vec![(-16, 16)], Vec::new());
    let inside = || vec![store(-16, 8), store(-12, 4)];
    assert_eq!(checked(inside()), Outcome::Holds);
    let outside = [inside(), vec![store(-24, 8)]].concat();
    assert!(matches!(checked(outside), Outcome::Unchecked(_)));
}

#[test]
fn an_access_across_two_objects_is_refuted() {
    let outcome = checked(vec![store(-12, 8)], vec![(-16, 8), (-8, 8)], Vec::new());
    assert!(matches!(outcome, Outcome::Refuted(_)));
}

#[test]
fn a_callee_reaching_past_the_object_it_is_passed_is_refuted() {
    let reach = |bytes| {
        vec![ArgumentReach {
            at: 0x1004,
            argument: 0,
            bytes,
        }]
    };
    let passing = || vec![call(vec![frame(-32), Expr::number(0)])];
    assert_eq!(
        checked(passing(), vec![(-32, 16)], reach(16)),
        Outcome::Holds
    );
    assert!(matches!(
        checked(passing(), vec![(-32, 16), (-16, 8)], reach(20)),
        Outcome::Refuted(_)
    ));
}

#[test]
fn accesses_in_a_landing_pad_are_checked_too() {
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let ret = || Stmt::ret(Expr::reg(0, 64));
    let checked = |stored: Stmt, pads: Vec<(u64, Vec<(u64, u64)>)>| {
        let reach = ArgumentReach {
            at: 0x1004,
            argument: 0,
            bytes: 8,
        };
        let objects = FrameObjects {
            objects: vec![(-16, 8), (-8, 8)],
            reaches: vec![reach],
        };
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = vec![
            block(0x1000, vec![call(vec![frame(-16)]), ret()]),
            block(0x1010, vec![stored, ret()]),
        ];
        ir.landing_pads = pads;
        check(&ir, &objects)
    };
    let pads = || vec![(0x1010, vec![(0x1000, 0x1010)])];
    assert_eq!(checked(store(-8, 8), pads()), Outcome::Holds);
    assert!(matches!(
        checked(store(-12, 8), pads()),
        Outcome::Refuted(_)
    ));
    assert!(matches!(
        checked(store(-8, 8), Vec::new()),
        Outcome::Unchecked(_)
    ));
}

/// Stores `addresses` in the slot at -40, loads it back and stores 8 bytes 8 past it.
fn through_a_slot(addresses: &[i64]) -> Vec<Stmt> {
    let mut stmts: Vec<Stmt> = addresses
        .iter()
        .map(|address| Stmt::store(frame(-40), frame(*address), 8))
        .collect();
    stmts.push(Stmt::assign(
        RegRef {
            index: 1,
            width: 64,
        },
        Expr::Load {
            addr: Box::new(frame(-40)),
            width: 8,
            signed: false,
        },
    ));
    stmts.push(Stmt::store(
        Expr::unfolded(BinOp::Add, Expr::reg(1, 64), Expr::number(8)),
        Expr::number(0),
        8,
    ));
    stmts
}

#[test]
fn an_access_through_an_address_kept_in_the_frame_is_followed() {
    let checked =
        |addresses: &[i64], objects| checked(through_a_slot(addresses), objects, Vec::new());
    let apart = || vec![(-40, 8), (-24, 8), (-16, 8)];
    let whole = || vec![(-40, 8), (-24, 16)];
    assert_eq!(checked(&[-24], whole()), Outcome::Holds);
    assert!(matches!(checked(&[-24], apart()), Outcome::Refuted(_)));
    assert!(matches!(checked(&[-20], whole()), Outcome::Refuted(_)));
    assert!(matches!(
        checked(&[-24, -16], whole()),
        Outcome::Unchecked(_)
    ));
}

#[test]
fn what_the_check_cannot_place_does_not_hold() {
    let checked = |stmts| checked(stmts, vec![(-32, 32)], Vec::new());
    let through = |addr| Stmt::store(addr, Expr::number(0), 8);
    let kept_outside = Stmt::store(Expr::reg(2, 64), frame(-32), 8);
    let loaded = Expr::Load {
        addr: Box::new(Expr::reg(2, 64)),
        width: 8,
        signed: false,
    };
    assert_eq!(checked(vec![through(loaded.clone())]), Outcome::Holds);
    for stmts in [
        vec![through(Expr::unfolded(
            BinOp::Add,
            frame(-32),
            Expr::reg(1, 64),
        ))],
        vec![kept_outside.clone()],
        vec![kept_outside, through(loaded)],
        vec![call(vec![frame(-32)])],
    ] {
        assert!(matches!(checked(stmts), Outcome::Unchecked(_)));
    }
}

#[test]
fn an_address_a_callee_may_find_otherwise_than_by_an_argument_does_not_hold() {
    let assign = |index: u16, value: Expr| Stmt::assign(RegRef { index, width: 64 }, value);
    let unknown = || {
        let mut unknown = call(Vec::new());
        if let StmtKind::Call(Call { args, .. }) = &mut unknown.kind {
            *args = None;
        }
        unknown
    };
    let checked = |stmts, reaches| checked(stmts, vec![(-48, 16), (-32, 32)], reaches);
    // The first argument register, of a call whose arguments are not known.
    let passing = |value| checked(vec![assign(7, value), unknown()], Vec::new());
    assert_eq!(passing(Expr::number(0)), Outcome::Holds);
    assert!(matches!(passing(frame(-32)), Outcome::Unchecked(_)));

    // An object that holds the address of the other.
    let given = |stored: Expr, bytes| {
        let keep = Stmt::store(frame(-40), stored, 8);
        let reach = ArgumentReach {
            at: 0x1004,
            argument: 0,
            bytes,
        };
        checked(vec![keep, call(vec![frame(-48)])], vec![reach])
    };
    assert_eq!(given(Expr::number(0), 16), Outcome::Holds);
    for bytes in [8, 16] {
        assert!(matches!(given(frame(-32), bytes), Outcome::Unchecked(_)));
    }

    // Bytes in no object.
    let reach = ArgumentReach {
        at: 0x1004,
        argument: 0,
        bytes: 8,
    };
    let bare = checked(vec![call(vec![frame(-64)])], vec![reach]);
    assert!(matches!(bare, Outcome::Unchecked(_)));

    // Half of a slot that holds an address.
    let half = Expr::Load {
        addr: Box::new(frame(-44)),
        width: 4,
        signed: false,
    };
    let keep = Stmt::store(frame(-48), frame(-32), 8);
    let read = checked(vec![keep, assign(1, half)], Vec::new());
    assert!(matches!(read, Outcome::Unchecked(_)));
}
