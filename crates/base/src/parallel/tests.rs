use super::*;

#[test]
fn an_item_starts_once_all_before_it_are_done_or_with_other_threads() {
    let items: Vec<usize> = (0..1000).collect();
    let done = AtomicUsize::new(0);
    in_order(&items, |item| {
        assert!(done.load(Ordering::SeqCst) + threads() > *item);
        done.fetch_add(1, Ordering::SeqCst);
    });
    assert_eq!(done.into_inner(), items.len());
}
