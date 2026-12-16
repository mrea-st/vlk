use super::*;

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
            lifts: vec![(targets(&[]), Arc::downgrade(&lifted))],
            blocks: lifted.clone(),
        },
    );
    lifts.keep_body(
        0x2000,
        Body {
            lifts: Vec::new(),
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
