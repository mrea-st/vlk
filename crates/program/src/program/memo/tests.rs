use super::*;

#[test]
fn an_answer_that_rests_on_one_being_decided_is_not_kept() {
    let memo: Memo<u64, bool> = Memo::default();
    let mut active = FxHashSet::default();
    let ask = |active: &mut FxHashSet<u64>| {
        memo.decide(1, active, false, |active| {
            let (inner, provisional) = memo.decide(2, active, false, |active| {
                memo.decide(1, active, false, |_| unreachable!("1 is being decided"))
            });
            assert!(!inner && provisional);
            (true, false)
        })
    };
    assert_eq!(ask(&mut active), (true, false));
    assert!(active.is_empty());
    assert_eq!(memo.entries(), [(1, true)]);
}

#[test]
fn computing_an_answer_may_ask_for_others() {
    let memo: Memo<u64, u64> = Memo::default();
    assert_eq!(memo.get_or(2, || memo.get_or(1, || 5) + 1), 6);
    assert_eq!(memo.get_or(2, || unreachable!("kept")), 6);
}
