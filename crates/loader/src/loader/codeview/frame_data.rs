//! The frame data of 32-bit x86 code: how a debugger finds the caller's frame from each
//! place in a function that has no frame register.

use crate::loader::image_reads::field;

/// The frame from an address on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct FrameData {
    pub start: u64,
    /// None where it is computed otherwise, as in a function that aligns its frame.
    pub base: Option<FrameBase>,
}

/// What the places of variables are counted from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FrameBase {
    /// The stack pointer on entry, this many bytes above esp.
    AboveEsp(i64),
    /// The place this many bytes above ebp.
    AboveEbp(i64),
}

/// Reads `entries`, whose addresses are relative to `base`. The programs that compute the
/// caller's registers are in `strings`.
pub(super) fn read(entries: &[u8], base: u64, strings: &[u8]) -> Vec<FrameData> {
    let read = |entry: &[u8; 32]| {
        let word = |at, width| field(entry, at, width, true);
        let program = usize::try_from(word(20, 4)?).ok()?;
        let taken = i64::try_from(word(8, 4)? + word(26, 2)?).ok()?;
        Some(FrameData {
            start: base.checked_add(word(0, 4)?)?,
            base: strings
                .get(program..)
                .and_then(|program| frame_base(program, taken)),
        })
    };
    entries.as_chunks().0.iter().filter_map(read).collect()
}

/// The value that `program` gives $T0 first, where `taken` bytes are pushed and reserved.
fn frame_base(program: &[u8], taken: i64) -> Option<FrameBase> {
    // Longer than any of the forms below.
    let program = &program[..program.len().min(32)];
    let end = program.iter().position(|byte| *byte == b'=')?;
    let value = std::str::from_utf8(&program[..end])
        .ok()?
        .strip_prefix("$T0 ")?;
    let words: Vec<_> = value.split_ascii_whitespace().collect();
    match words[..] {
        [".raSearch"] => Some(FrameBase::AboveEsp(taken)),
        ["$ebp"] => Some(FrameBase::AboveEbp(0)),
        ["$ebp", above, "+"] => above.parse().ok().map(FrameBase::AboveEbp),
        _ => None,
    }
}

/// The frame in the body of the function whose code is in `code`: the last that begins in
/// it, as each step of the prologue may have its own. `frames` are in order.
pub(super) fn of_body(frames: &[FrameData], code: std::ops::Range<u64>) -> Option<FrameData> {
    let next = frames.partition_point(|frame| frame.start < code.end);
    let last = frames[..next].last()?;
    (last.start >= code.start).then_some(*last)
}

#[cfg(test)]
mod tests {
    use super::{FrameBase, FrameData, of_body, read};

    fn entry(start: u32, locals: u32, program: u32, saved: u16) -> Vec<u8> {
        let mut entry = [start, 0, locals, 0, 0, program]
            .map(u32::to_le_bytes)
            .concat();
        entry.extend([0, 0]);
        entry.extend(saved.to_le_bytes());
        entry.extend([0; 4]);
        entry
    }

    #[test]
    fn the_program_tells_what_places_are_counted_from() {
        let programs = [
            "$T0 .raSearch = $eip $T0 ^ = ",
            "$T0 $ebp 4 + = $eip $T0 ^ = ",
            "$T0 $ebp = $eip $T0 4 + ^ = ",
            "$T1 $ebp 4 + = $T0 $T1 4 - 32 @ = ",
        ];
        let mut strings = Vec::new();
        let [entry_esp, above_ebp, at_ebp, aligned] = programs.map(|program| {
            let at = strings.len() as u32;
            strings.extend(program.bytes().chain([0]));
            at
        });
        let entries = [
            entry(0x10, 0, entry_esp, 0),
            entry(0x12, 16, entry_esp, 8),
            entry(0x40, 0, above_ebp, 4),
            entry(0x50, 4, at_ebp, 4),
            entry(0x60, 0, aligned, 0),
            entry(0x70, 0, 900, 0),
        ];
        let frames = read(&entries.concat(), 0x1000, &strings);
        let frame = |start, base| FrameData { start, base };
        let expected = [
            frame(0x1010, Some(FrameBase::AboveEsp(0))),
            frame(0x1012, Some(FrameBase::AboveEsp(24))),
            frame(0x1040, Some(FrameBase::AboveEbp(4))),
            frame(0x1050, Some(FrameBase::AboveEbp(0))),
            frame(0x1060, None),
            frame(0x1070, None),
        ];
        assert_eq!(frames, expected);
        assert_eq!(of_body(&frames, 0x1010..0x1030), Some(expected[1]));
        assert_eq!(of_body(&frames, 0x1020..0x1030), None);
        assert_eq!(of_body(&frames, 0x1000..0x1010), None);
    }
}
