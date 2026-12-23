//! The bytes of constant data the application checked reads, which memory always holds.

use std::collections::BTreeMap;

use vlk_smt::smt::constant;

thread_local! {
    static CONSTANT_READS: std::cell::RefCell<BTreeMap<u64, u8>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// Runs `f` with memory taken to hold the bytes `reads` wherever its
/// state is unknown: on entry and after a call.
pub(crate) fn with<R>(reads: &BTreeMap<u64, u8>, f: impl FnOnce() -> R) -> R {
    let saved = CONSTANT_READS.replace(reads.clone());
    let result = f();
    CONSTANT_READS.set(saved);
    result
}

/// That the byte at `address` is one of the constant bytes, which a store
/// leaves as it is; none when there are none.
pub(crate) fn within(address: &str) -> Option<String> {
    CONSTANT_READS.with_borrow(|reads| {
        let mut runs: Vec<(u64, u64)> = Vec::new();
        for &at in reads.keys() {
            match runs.last_mut() {
                Some((_, last)) if last.checked_add(1) == Some(at) => *last = at,
                _ => runs.push((at, at)),
            }
        }
        (!runs.is_empty()).then(|| {
            let mut within = String::from("(or");
            for (first, last) in runs {
                within.push_str(&format!(
                    " (and (bvuge {address} {}) (bvule {address} {}))",
                    constant(first),
                    constant(last)
                ));
            }
            within.push(')');
            within
        })
    })
}

/// The constant byte at `address`, which memory always holds.
pub(crate) fn byte(address: u64) -> Option<u8> {
    CONSTANT_READS.with_borrow(|reads| reads.get(&address).copied())
}

/// That the memory `memory` holds the constant bytes, as a conjunction; none
/// when there are none.
pub(crate) fn holds(memory: &str) -> Option<String> {
    CONSTANT_READS.with_borrow(|reads| {
        (!reads.is_empty()).then(|| {
            let mut held = String::from("(and");
            for (address, value) in reads {
                held.push_str(&format!(
                    " (= (select {memory} {}) #x{value:02x})",
                    constant(*address)
                ));
            }
            held.push(')');
            held
        })
    })
}
