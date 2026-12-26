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
        let recorded = lifts.record(addr, 0x40, &targets(starts), Vec::new(), true, blocks());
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

    lifts.forget_function(0x1000);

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
        let answers = vec![(0x2000, summary)];
        lifts
            .record(
                0x1000,
                0x40,
                &targets(&[]),
                answers,
                arity.is_none(),
                blocks(),
            )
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
