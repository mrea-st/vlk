use super::*;
use crate::program::Arguments;
use vlk_types::types::Convention;

fn blocks() -> Lifted {
    Ok(Arc::new(Vec::new()))
}

fn targets(starts: &[u64]) -> FxHashSet<u64> {
    starts.iter().copied().collect()
}

#[test]
fn forgetting_a_function_drops_all_its_lifts_and_its_body() {
    let lifts = Lifts::default();
    for (addr, starts) in [
        (0x1000, &[][..]),
        (0x1000, &[0x1010]),
        (0x1000, &[0x1010, 0x1020]),
        (0x2000, &[]),
    ] {
        let recorded = lifts.record(addr, 0x40, &targets(starts), Answers::default(), blocks());
        assert!(recorded.is_ok(), "recorded lift of {addr:#x}");
    }
    let kept = |addr, starts: &[u64]| {
        lifts
            .find(addr, 0x40, &targets(starts), |_, _| true)
            .is_some()
    };
    let lifted = lifts
        .find(0x1000, 0x40, &targets(&[]), |_, _| true)
        .expect("kept lift")
        .expect("lifted blocks");
    lifts.keep_body(
        0x1000,
        Body {
            lift: Arc::downgrade(&lifted),
            tables: Arc::default(),
            blocks: lifted.clone(),
        },
    );
    lifts.keep_body(
        0x2000,
        Body {
            lift: Arc::downgrade(&lifted),
            tables: Arc::default(),
            blocks: lifted,
        },
    );

    assert_eq!(lifts.functions(), 2);
    lifts.forget_function(0x1000);

    assert_eq!(lifts.functions(), 1);
    assert!(!kept(0x1000, &[]), "lift without extra starts");
    assert!(!kept(0x1000, &[0x1010]), "lift with one extra start");
    assert!(
        !kept(0x1000, &[0x1010, 0x1020]),
        "lift with two extra starts"
    );
    assert!(
        lifts.body(0x1000).is_none(),
        "body of the forgotten function"
    );
    assert!(kept(0x2000, &[]), "lift of another function");
    assert!(lifts.body(0x2000).is_some(), "body of another function");
}

#[test]
fn few_lifts_of_a_function_are_kept_and_the_one_without_summaries_among_them() {
    let lifts = Lifts::default();
    let taking = |arity: Option<usize>| Summary {
        arguments: arity.map(|count| Arc::new(Arguments::leading(Convention::SysV, count, 0))),
        ..Summary::default()
    };
    let record = |arity: Option<usize>| {
        let summary = taking(arity);
        let answers = Answers::from_iter([(0x2000, summary)]);
        lifts
            .record(0x1000, 0x40, &targets(&[]), answers, blocks())
            .expect("lifted blocks")
    };
    let plain = record(None);
    for arity in 0..5 {
        record(Some(arity));
    }
    let found = |arity: Option<usize>| {
        lifts
            .find(0x1000, 0x40, &targets(&[]), |_, summary| {
                *summary == taking(arity)
            })
            .map(|found| found.expect("lifted blocks"))
    };
    assert!(found(None).is_some_and(|kept| Arc::ptr_eq(&kept, &plain)));
    assert!(found(Some(4)).is_some());
    assert!(found(Some(2)).is_none());
}

fn constants(count: u64) -> Vec<Block> {
    vec![Block {
        start: 0x1000,
        stmts: (0..count)
            .map(|at| vlk_ir::ir::Stmt::branch(u64::MAX - at))
            .collect(),
    }]
}

#[test]
fn a_packed_lift_is_found_while_nothing_is_known_of_its_callees() {
    let packed = PackedLifts::default();
    let none = targets(&[]);
    let unknown = Answers::from_iter([(0x2000, Summary::default())]);
    packed.keep(0x1000, 0x40, &none, &unknown, &constants(3));
    let found = packed.find(0x1000, 0x40, &none, |callee| callee == 0x2000);
    let stmts = |blocks: Vec<Block>| blocks.into_iter().flat_map(|block| block.stmts);
    assert!(found.is_some_and(|found| stmts(found).eq(stmts(constants(3)))));
    assert!(packed.find(0x1000, 0x40, &none, |_| false).is_none());
    assert!(packed.find(0x1000, 0x48, &none, |_| true).is_none());
    assert!(
        packed
            .find(0x1000, 0x40, &targets(&[0x1010]), |_| true)
            .is_none()
    );

    let noreturn = Summary {
        noreturn: true,
        ..Summary::default()
    };
    let known = Answers::from_iter([(0x2000, noreturn)]);
    packed.keep(0x3000, 0x40, &none, &known, &constants(3));
    assert!(packed.find(0x3000, 0x40, &none, |_| true).is_none());
}

#[test]
fn packed_lifts_not_asked_for_make_room() {
    let packed = PackedLifts::default();
    let none = targets(&[]);
    // At 12 bytes a statement, three of them fit into the room and four do not.
    let large = constants(25_000);
    let keep = |addr| packed.keep(addr, 0x40, &none, &Answers::default(), &large);
    let kept = |addr| packed.find(addr, 0x40, &none, |_| true).is_some();
    for addr in [1, 2, 3] {
        keep(addr);
    }
    assert!(kept(1));
    keep(4);
    assert_eq!([1, 2, 3, 4].map(kept), [true, false, true, true]);
    packed.keep(5, 0x40, &none, &Answers::default(), &constants(200_000));
    assert_eq!([1, 2, 3, 4, 5].map(kept), [true, false, true, true, false]);
}
