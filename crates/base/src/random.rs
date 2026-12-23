//! The values of `SplitMix64`, for states that must be the same on every run.

/// What the generator adds to its state for each value.
pub const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

/// The value the generator gives for `state`.
#[must_use]
pub fn mix(mut state: u64) -> u64 {
    state = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    state = (state ^ (state >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    state ^ (state >> 31)
}

/// The next value of the sequence `state` is in.
pub fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(GAMMA);
    mix(*state)
}

#[cfg(test)]
mod tests;
