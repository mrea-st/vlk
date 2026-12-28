//! Bytes that stay outside the memory of the module until it reads some of them.

use std::cell::RefCell;
use std::collections::BTreeMap;

use vlk::service::Storage;
use wasm_bindgen::prelude::wasm_bindgen;

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_name = Uint8Array, typescript_type = "Uint8Array")]
    pub type Bytes;
    #[wasm_bindgen(method, getter)]
    fn length(this: &Bytes) -> u32;
    #[wasm_bindgen(method)]
    fn subarray(this: &Bytes, start: u32, end: u32) -> Vec<u8>;
}

thread_local! {
    /// What each [`Outside`] stands for, since a value of the host belongs to one thread.
    static HELD: RefCell<BTreeMap<u32, Bytes>> = const { RefCell::new(BTreeMap::new()) };
}

pub struct Outside(u32);

impl Outside {
    pub fn new(bytes: Bytes) -> Self {
        HELD.with_borrow_mut(|held| {
            let number = held.last_key_value().map_or(0, |(last, _)| last + 1);
            held.insert(number, bytes);
            Self(number)
        })
    }
}

impl Storage for Outside {
    fn read(&self, start: u64, length: u64) -> Option<Vec<u8>> {
        let end = u32::try_from(start.checked_add(length)?).ok()?;
        HELD.with_borrow(|held| {
            let bytes = held.get(&self.0)?;
            (end <= bytes.length()).then(|| bytes.subarray(start as u32, end))
        })
    }
}

impl Drop for Outside {
    fn drop(&mut self) {
        HELD.with_borrow_mut(|held| held.remove(&self.0));
    }
}
