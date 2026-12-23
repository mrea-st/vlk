#![no_main]

mod input;

/// How many functions of one input are rendered. The count bounds a run instead of a clock,
/// so that an input gives the same run every time.
const FUNCTIONS: usize = 4;
const INPUT_BYTES: usize = 64 << 10;

libfuzzer_sys::fuzz_target!(|bytes: &[u8]| {
    if bytes.len() > INPUT_BYTES {
        return;
    }
    if let Ok(mut binary) = vlk::service::Binary::open(input::path(bytes)) {
        for addr in binary.code_functions().into_iter().take(FUNCTIONS) {
            let _ = binary.decompile(addr, None);
        }
    }
});
